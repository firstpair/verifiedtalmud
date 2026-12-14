import VerifiedTalmud.Catalog
/-! 20b:8–9. Rav Safra reports Rabbi Ami in Rabbi Yoḥanan’s name: he is exempt, for the first lifting was not for carrying out. The first flag marks a lifting made for that purpose, the second the carrying out. Since the lifting would not make him liable, the Gemara gives another reason: he may fix the manger and bring the bucket back in, carrying with a lifting made for that purpose. -/
namespace Talmud.MovedFromCornerToCornerThenCarriedOut
open Catalog

def paragraph8 : List String := ["וכי", "האי", "גוונא", "מי", "מיחייב", "והאמר", "רב", "ספרא", "אמר", "ר'", "אמי", "אמר", "ר'", "יוחנן", "המפנה", "חפציו", "מזוית", "לזוית", "ונמלך", "עליהן", "והוציאן", "פטור", "שלא", "היתה", "עקירה", "משעה", "ראשונה", "לכך"]
def paragraph9 : List String := ["אלא", "זמנין", "דמתקן", "ליה", "והדר", "מעייל", "ליה", "וקא", "מעייל", "מרשות", "הרבים", "לרשות", "היחיד"]

def words : List String := paragraph8 ++ paragraph9
abbrev liable (liftedToCarryOut carriedOut : Bool) := liftedToCarryOut && carriedOut

def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((words.drop 6).take 2 = ["רב", "ספרא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 10).take 1 = ["אמי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 1 = ["יוחנן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-safra» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 22).take 6 = ["שלא", "היתה", "עקירה", "משעה", "ראשונה", "לכך"]) ∧
    (liable false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-safra» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 28).take 7 = ["אלא", "זמנין", "דמתקן", "ליה", "והדר", "מעייל", "ליה"]) ∧
    (liable true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MovedFromCornerToCornerThenCarriedOut
