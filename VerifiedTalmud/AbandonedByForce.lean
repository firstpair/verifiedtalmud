import VerifiedTalmud.Catalog
/-! 39a:1–2. By force. Sharecropper. -/
namespace Talmud.AbandonedByForce
open Catalog

def paragraph1 : List String := ["נטושים", "דבע\"כ", "דכתיב", "(שמות", "כג,", "יא)", "והשביעית", "תשמטנה", "ונטשתה", "אפקעתא", "דמלכא", "רטושים", "דמדעתן", "דכתיב", "(הושע", "י,", "יד)", "אם", "על", "בנים", "רוטשה"]
def paragraph2 : List String := ["תנא", "וכולם", "שמין", "להם", "כאריס", "אהייא", "אילימא", "אשבויין", "השתא", "זריז", "ונשכר", "הוה", "מאי", "דאשבח", "מיבעיא", "אלא", "ארטושים", "והא", "מוציאין", "אותן", "מידו", "קתני"]

def words : List String := paragraph1 ++ paragraph2
abbrev appraised5346 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["נטושים", "דבע\"כ"]) ∧
    (appraised5346 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 4 = ["וכולם", "שמין", "להם", "כאריס"]) ∧
    (appraised5346 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbandonedByForce
