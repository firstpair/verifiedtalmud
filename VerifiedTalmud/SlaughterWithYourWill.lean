import VerifiedTalmud.Catalog
/-! 110a:22–23. The flags mark a slaughterer aware of the act and slaughter for the sake of the bull. Rav Huna answers Shmuel from “he shall slaughter the bull”: slaughter must be meant as such. The flags mark the known mitzva and an additional verse. Shmuel had the mitzva already; Rav Huna derives that it is indispensable from “with your will you shall slaughter it”. -/
namespace Talmud.SlaughterWithYourWill
open Catalog

def paragraph22 : List String := ["כדבעא", "מיניה", "שמואל", "מרב", "הונא", "מנין", "למתעסק", "בקדשים", "שהוא", "פסול", "שנאמר", "ושחט", "את", "בן", "הבקר", "שתהא", "שחיטה", "לשם", "בן", "בקר"]
def paragraph23 : List String := ["אמר", "לו", "זו", "בידינו", "הוא", "לעכב", "מנין", "תלמוד", "לאמר", "לרצונכם", "תזבחהו", "לדעתכם", "זבחו:"]

def words : List String := paragraph22 ++ paragraph23
abbrev fit (aware forTheBull : Bool) := aware && forTheBull
abbrev indispensable (mitzva extraVerse : Bool) := mitzva && extraVerse

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 1 = ["שמואל"]) else
  if p = «rav-huna» then decide ((words.drop 3).take 2 = ["מרב", "הונא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 15).take 5 = ["שתהא", "שחיטה", "לשם", "בן", "בקר"]) ∧
    (fit true true = true ∧ fit false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (m : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 29).take 3 = ["לרצונכם", "תזבחהו", "לדעתכם"]) ∧
    (indispensable true true = true ∧ indispensable m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.SlaughterWithYourWill
