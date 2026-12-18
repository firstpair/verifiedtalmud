import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 27a:12-13. Rav Pappa extends the explanation of Rabbi Shimon’s view to the parallel opinions.
MODEL: Represent the proposed principle by a different-kind admixture implying nullification. Compare whether agreement on an outcome requires agreement on the reason, without settling the later challenge.
-/
namespace Talmud.SharedImpurityReason
open Catalog

def test (v w : Person) (m n : Prop) := v=«rav-pappa» ∧ w=«shimon-bar-yochai» ∧ ((m → n))

def attribution12 : List String := ["יתיב", "רב", "פפא", "אחורי", "דרב", "ביבי", "קמיה", "דרב", "המנונא", "ויתיב", "וקאמר", "מאי", "טעמא", "דרבי", "שמעון", "קסבר", "כל", "טומאה", "שנתערב", "בה", "ממין", "אחר", "בטלה"]
def attribution13 : List String := ["אמר", "להו", "רב", "פפא", "היינו", "נמי", "טעמייהו", "דרבי", "יהודה", "ורבי", "יוסי", "אחיכו", "עליה", "מאי", "שנא", "פשיטא"]

def participant (p : Person) : Bool :=
  if p = «rav-bivi» then decide ((attribution12.drop 4).take 2 = ["דרב", "ביבי"]) else
  if p = «rav-hamnuna-unspecified-bavli» then decide ((attribution12.drop 7).take 2 = ["דרב", "המנונא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution13.drop 7).take 2 = ["דרבי", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((attribution13.drop 9).take 2 = ["ורבי", "יוסי"]) else
  false

theorem criterion (m n : Prop) :
    (participant «rav-bivi» = true ∧
     participant «rav-hamnuna-unspecified-bavli» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-yose-b-chalafta» = true) ∧
    (test «rav-pappa» «shimon-bar-yochai» m n ∧ test «rav-pappa» «shimon-bar-yochai» (¬m) n ↔ n) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-pappa»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (m n : Prop) :
    (participant «rav-bivi» = true ∧
     participant «rav-hamnuna-unspecified-bavli» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-yose-b-chalafta» = true) ∧
    (¬test «rav-pappa» «shimon-bar-yochai» m n ↔ m ∧ ¬n) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-pappa»,«shimon-bar-yochai»] at * <;> grind

end Talmud.SharedImpurityReason
