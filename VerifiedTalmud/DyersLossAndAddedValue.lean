import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 98b:22. In the proposed proof continued at 99a:1, the cloth has already gained value. With positive gain, paying only for the raw wool distinguishes who acquired that improvement. Use Shmuel’s answer on 99a:2. At the instant of dipping the gain can be zero, so either ownership theory yields the same payment. -/
namespace Talmud.DyersLossAndAddedValue
open Catalog

def words : List String := ["לימא", "מסייע", "ליה", "הנותן", "צמר", "לצבע"]

def context98bp16 : List String := ["גמ׳", "אמר", "רב", "אסי", "לא", "שנו", "אלא", "שנתן", "לחרש", "שידה", "תיבה", "ומגדל", "לנעץ", "בהן", "מסמר", "ונעץ", "בהן", "מסמר", "ושיברן", "אבל", "נתן", "לחרש", "עצים", "לעשות", "שידה", "תיבה", "ומגדל", "ועשה", "מהן", "שידה", "תיבה", "ומגדל", "ושיברן", "פטור"]
def context99ap1 : List String := ["והקדיחו", "יורה", "נותן", "לו", "דמי", "צמרו", "דמי", "צמרו", "אין", "דמי", "צמרו", "ושבחו", "לא", "לאו", "שהקדיחו", "לאחר", "נפילה", "דאיכא", "שבחא", "ושמע", "מינה", "אומן", "קונה", "בשבח", "כלי"]
def context99ap2 : List String := ["אמר", "שמואל", "הכא", "במאי", "עסקינן", "כגון", "שהקדיחו", "בשעת", "נפילה", "דליכא", "שבחא", "אבל", "הקדיחו", "לאחר", "נפילה", "מאי", "נותן", "לו", "דמי", "צמרו", "ושבחו", "לימא", "שמואל", "לית", "ליה", "דרב", "אסי"]
def award (artisanOwns : Bool) (raw gain : Nat) :=
  if artisanOwns then raw else raw + gain
def inPassage (p : Person) : Bool :=
  if p = «rav-asi-bk98b» then decide ((context98bp16.drop 1).take 3 = ["אמר", "רב", "אסי"]) else
  false

theorem textualCase (owns : Bool) (raw gain : Nat) (h : 0 < gain) :
    (inPassage «rav-asi-bk98b» = true ∧
     (words.drop 0).take 3 = ["לימא", "מסייע", "ליה"] ∧
     (words.drop 3).take 3 = ["הנותן", "צמר", "לצבע"]) ∧
    (((context99ap1.drop 0).take 6 = ["והקדיחו", "יורה", "נותן", "לו", "דמי", "צמרו"] ∧ (context99ap2.drop 5).take 6 = ["כגון", "שהקדיחו", "בשעת", "נפילה", "דליכא", "שבחא"]) ∧ (award owns raw gain = raw ↔ owns = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases owns <;> simp [award] <;> omega

theorem consequence (raw : Nat) :
    (inPassage «rav-asi-bk98b» = true ∧
     (words.drop 3).take 3 = ["הנותן", "צמר", "לצבע"]) ∧
    (((context99ap1.drop 0).take 6 = ["והקדיחו", "יורה", "נותן", "לו", "דמי", "צמרו"] ∧ (context99ap2.drop 5).take 6 = ["כגון", "שהקדיחו", "בשעת", "נפילה", "דליכא", "שבחא"]) ∧ (award true raw 0 = award false raw 0)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [award]

end Talmud.DyersLossAndAddedValue
