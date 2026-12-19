import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 84a:5. The school of Rabbi Yishmael invokes purification by immersion for a bed. For earthenware assume neither the object nor its kind supplies that capacity. Under those assumptions the later refinement gives the same exclusion. Rabbi Ila’s objection continues at 84b. Rabbi Ḥanina invokes another member of the same kind that can be immersed. Compare this classificatory test with the individual test, apart from other conditions for impurity. -/
namespace Talmud.ImmersionAndTheClassOfMats
open Catalog

def words : List String := ["דבי", "ר'", "ישמעאל", "תנא", "(ויקרא", "טו,", "כו)", "כמשכב", "נדתה", "יהיה", "לה", "מקיש", "משכבה", "לה", "מה", "היא", "אית", "לה", "טהרה", "במקוה", "אף", "משכבה", "נמי", "אית", "לה", "טהרה", "במקוה", "לאפוקי", "כלי", "חרס", "דלית", "ליה", "טהרה", "במקוה", "מתיב", "ר'", "אילעא", "מפץ", "במת", "מנין"]

def context84ap5 : List String := ["דבי", "ר'", "ישמעאל", "תנא", "(ויקרא", "טו,", "כו)", "כמשכב", "נדתה", "יהיה", "לה", "מקיש", "משכבה", "לה", "מה", "היא", "אית", "לה", "טהרה", "במקוה", "אף", "משכבה", "נמי", "אית", "לה", "טהרה", "במקוה", "לאפוקי", "כלי", "חרס", "דלית", "ליה", "טהרה", "במקוה", "מתיב", "ר'", "אילעא", "מפץ", "במת", "מנין"]
def context84bp1 : List String := ["ודין", "הוא", "ומה", "פכין", "קטנים", "שטהורין", "בזב", "טמאים", "במת", "מפץ", "שטמא", "בזב", "אינו", "דין", "שיהא", "טמא", "במת", "ואמאי", "הא", "לית", "ליה", "טהרה", "במקוה", "א\"ל", "ר'", "חנינא", "שאני", "התם", "הואיל", "ואיכא", "במינו"]
def test (thisObject sameKind relax : Bool) := thisObject || (sameKind && relax)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((context84ap5.drop 0).take 3 = ["דבי", "ר'", "ישמעאל"]) else
  if p = «rabbi-ilaa» then decide ((context84ap5.drop 35).take 2 = ["ר'", "אילעא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((context84bp1.drop 24).take 2 = ["ר'", "חנינא"]) else
  false

theorem textualCase (relax : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 11).take 3 = ["מקיש", "משכבה", "לה"] ∧
     (words.drop 20).take 7 = ["אף", "משכבה", "נמי", "אית", "לה", "טהרה", "במקוה"] ∧
     (words.drop 27).take 7 = ["לאפוקי", "כלי", "חרס", "דלית", "ליה", "טהרה", "במקוה"]) ∧
    (test false false relax = false ∧ test true false relax = true) := by
  refine ⟨by decide, ?_⟩
  cases relax <;> decide

theorem consequence (item kind : Bool) :
    (inPassage «rabbi-ilaa» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 34).take 6 = ["מתיב", "ר'", "אילעא", "מפץ", "במת", "מנין"]) ∧
    (((context84bp1.drop 26).take 5 = ["שאני", "התם", "הואיל", "ואיכא", "במינו"]) ∧ (test item kind true ≠ test item kind false ↔ item = false ∧ kind = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases item <;> cases kind <;> decide

end Talmud.ImmersionAndTheClassOfMats
