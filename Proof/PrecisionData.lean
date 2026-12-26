import PrecisionTransport
import AxisUniform
import RadicalAdapt

set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM do
  PrecisionTransport.liftBlock [
    (`FreeNet.Distributed.Twelve.ShellScale.Code.Scalar, `PairedInteger.Radical.Tame),
    (`FreeNet.Distributed.Twelve.ShellScale.Code.Scalar.change, `PairedInteger.Radical.Tame.change),
    (`FreeNet.Distributed.Twelve.ShellScale.Code.Scalar.choose, `PairedInteger.Radical.Tame.choose),
    (`TriangleTree.Book.Output.select, `PairedInteger.Radical.select),
    (`FreeNet.Distributed.Twelve.ShellScale.Code.Scalar.sqrt, `PairedInteger.Radical.Tame.sqrt),
    (`FreeNet.Distributed.Twelve.ShellScale.Code.Scalar.add, `PairedInteger.Radical.Tame.add),
    (`FreeNet.Distributed.Twelve.ShellScale.Code.Scalar.mul, `PairedInteger.Radical.Tame.mul),
    (`FreeNet.Distributed.Twelve.ShellScale.Code.Scalar.one, `PairedInteger.Radical.Tame.one),
    (`FreeNet.Distributed.Twelve.ShellScale.Code.Scalar.neg, `PairedInteger.Radical.Tame.neg),
    (`FreeNet.Distributed.Twelve.ShellScale.Code.Scalar.natural, `PairedInteger.Radical.natural),
    (`FreeNet.Distributed.Twelve.ShellScale.Code.Scalar.pow, `PairedInteger.Radical.Tame.pow),
    (`FreeNet.Distributed.Twelve.ShellScale.Code.Scalar.zero, `PairedInteger.Radical.Tame.zero),
    (`FreeNet.Distributed.Twelve.ShellScale.Code.Scalar.div, `PairedInteger.Radical.Tame.div),
    (`TriangleTree.SmallTest.bundle, `PairedInteger.Radical.tameBundle),
    (`FreeNet.Distributed.Twelve.ShellScale.Code.Scalar.sub, `PairedInteger.Radical.Tame.sub),
    (`FreeNet.Distributed.Twelve.ShellScale.Code.Scalar.numeral, `PairedInteger.Radical.Tame.numeral),
    (`FreeNet.Distributed.Twelve.ShellScale.Code.frontScale, `PairedInteger.Radical.frontScale)] [
    `FreeNet.Distributed.Twelve.ShellScale.Code.VectorData,
    `TriangleTree.SmallTest.Spatial,
    `TriangleTree.SmallTest.OnSites,
    `FreeNet.Distributed.Twelve.ShellScale.Code.Scalar.branch,
    `FreeNet.Distributed.Twelve.ShellScale.Code.VectorData.thd,
    `FreeNet.Distributed.Twelve.ShellScale.Code.VectorData.fst,
    `FreeNet.Distributed.Twelve.ShellScale.Code.VectorData.snd,
    `TriangleTree.Book.Output.vector_cases,
    `FreeNet.Distributed.Twelve.ShellScale.Code.VectorData.inner,
    `FreeNet.Distributed.Twelve.ShellScale.Code.VectorData.square,
    `TriangleTree.SmallTest.radius_read,
    `TriangleTree.SmallTest.intCost,
    `TriangleTree.SmallTest.product,
    `TriangleTree.SmallTest.series,
    `TriangleTree.SmallTest.param,
    `TriangleTree.SmallTest.coefficient,
    `TriangleTree.SmallTest.absolute,
    `TriangleTree.SmallTest.toll,
    `TriangleTree.SmallTest.write,
    `TriangleTree.SmallTest.select,
    `TriangleTree.SmallTest.uniform,
    `TriangleTree.Crossing.Canonical.readMin,
    `TriangleTree.Crossing.Canonical.readMax,
    `TriangleTree.Crossing.Canonical.twice_read,
    `TriangleTree.Crossing.Canonical.accuracy_read,
    `TriangleTree.Crossing.Canonical.coefficient_read,
    `TriangleTree.Book.Attach.radius_read,
    `TriangleTree.Crossing.Canonical.scalar,
    `TriangleTree.Book.Attach.uniform,
    `TriangleTree.Book.Output.quota_read,
    `TriangleTree.Crossing.Canonical.chosen,
    `FreeNet.Distributed.Twelve.ShellScale.Code.Scalar.aim]

#print axioms Numeric.TriangleTree.Crossing.Canonical.chosen
#print axioms Numeric.TriangleTree.SmallTest.uniform

