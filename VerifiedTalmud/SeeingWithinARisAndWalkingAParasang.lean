import VerifiedTalmud.Catalog
/-! 33a:5–6. One seventh and a half of a mil of two thousand cubits is two thousand times two over fifteen, about two hundred sixty-six cubits. He may take payment for the walking, while the unloading itself is done free. -/
namespace Talmud.SeeingWithinARisAndWalkingAParasang
open Catalog

def paragraph5 : List String := ["ת\"ר", "(שמות", "כג,", "ה)", "כי", "תראה", "יכול", "אפי'", "מרחוק", "ת\"ל", "כי", "תפגע", "אי", "כי", "תפגע", "יכול", "פגיעה", "ממש", "ת\"ל", "כי", "תראה", "ואיזו", "היא", "ראייה", "שיש", "בה", "פגיעה", "שיערו", "חכמים", "אחד", "משבע", "ומחצה", "במיל", "וזה", "הוא", "ריס"]
def paragraph6 : List String := ["תנא", "ומדדה", "עמו", "עד", "פרסה", "אמר", "רבה", "בר", "בר", "חנה", "ונוטל", "שכר:"]

def words : List String := paragraph5 ++ paragraph6
abbrev mayTakePay (forUnloading forWalking : Bool) := forWalking && !forUnloading

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 42).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase (mil : Nat) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 27).take 6 = ["שיערו", "חכמים", "אחד", "משבע", "ומחצה", "במיל"]) ∧
    (mil = 2000 → mil * 2 / 15 = 266) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 37).take 4 = ["ומדדה", "עמו", "עד", "פרסה"]) ∧
    (mayTakePay false true = true ∧ mayTakePay true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeeingWithinARisAndWalkingAParasang
