import VerifiedTalmud.Catalog
/-! 66b:13. The first flag marks a blemished priest, the second that he performed the service. The covenant of peace is given when he is whole, not when he is lacking. The written word שלום has four letters; with its vav broken it reads as שלם, three letters, meaning whole. -/
namespace Talmud.VavOfPeaceIsBroken
open Catalog

def words : List String := ["בעל", "מום", "דעבודתו", "פסולה", "מנלן", "אמר", "רב", "יהודה", "אמר", "שמואל", "דאמר", "קרא", "(במדבר", "כה,", "יב)", "לכן", "אמור", "הנני", "נותן", "לו", "את", "בריתי", "שלום", "כשהוא", "שלם", "ולא", "כשהוא", "חסר", "והא", "שלום", "כתיב", "אמר", "רב", "נחמן", "וי\"ו", "דשלום", "קטיעה", "היא"]

abbrev serviceValid (blemished served : Bool) : Bool := served && !blemished
abbrev readLetters (written broken : Nat) : Nat := written - broken

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 5 = ["אמר", "רב", "יהודה", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 8).take 3 = ["אמר", "שמואל", "דאמר"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 31).take 3 = ["אמר", "רב", "נחמן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 23).take 5 = ["כשהוא", "שלם", "ולא", "כשהוא", "חסר"]) ∧
    (serviceValid b true = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (w b : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 35).take 3 = ["דשלום", "קטיעה", "היא"]) ∧
    (w = 4 → b = 1 → readLetters w b = 3) := by
  refine ⟨by decide, ?_⟩
  unfold readLetters
  omega

end Talmud.VavOfPeaceIsBroken
