import VerifiedTalmud.Catalog
/-! 66a:15. Contrast qualification by appointment alone with an imagined priesthood condition. On an ordinary day with a pure escort, only a designated non-priest distinguishes them. The three readings require prior appointment and permit the mission despite either impediment. Rav Sheshet supplies the sick goat as the Sabbath example. Model only these conditions. -/
namespace Talmud.TheAppointedEscort
open Catalog

def words : List String := ["מסרו", "למי", "שמוליכו", "ת\"ר", "איש", "להכשיר", "את", "הזר", "עתי"]
def context66bp1 : List String := ["שיהא", "מזומן", "עתי", "ואפילו", "בשבת", "עתי", "ואפי'", "בטומאה"]
def context66bp2 : List String := ["איש", "להכשיר", "את", "הזר", "פשיטא", "מהו", "דתימא", "כפרה", "כתיבא", "ביה", "קמ\"ל"]
def context66bp3 : List String := ["עתי", "ואפילו", "בשבת", "למאי", "הלכתא", "אמר", "רב", "ששת", "לומר", "שאם", "היה", "חולה", "מרכיבו", "על", "כתפו"]


def escort (selected priest sabbath impure needPriest fixedTime : Bool) :=
  selected && (!needPriest || priest) && (fixedTime || (!sabbath && !impure))

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((context66bp3.drop 5).take 3 = ["אמר", "רב", "ששת"]) else
  false

theorem ordinaryIsraelite (s p : Bool) :
    ((context66bp2.drop 7).take 3 = ["כפרה", "כתיבא", "ביה"] ∧
     (words.drop 4).take 4 = ["איש", "להכשיר", "את", "הזר"]) ∧
    (escort s p false false false true ≠ escort s p false false true true ↔ s = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

theorem fixedTime (s p sh i : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (context66bp1.drop 0).take 2 = ["שיהא", "מזומן"] ∧
     (context66bp1.drop 3).take 2 = ["ואפילו", "בשבת"] ∧
     (context66bp1.drop 7).take 1 = ["בטומאה"] ∧
     (words.drop 8).take 1 = ["עתי"]) ∧
    (escort s p sh i false true = s ∧ (escort s p sh i false true ≠ escort s p sh i false false ↔ s = true ∧ (sh = true ∨ i = true))) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> cases sh <;> cases i <;> decide

end Talmud.TheAppointedEscort
