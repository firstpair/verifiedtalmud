import VerifiedTalmud.Catalog
/-! 38b:1–2. Days of the week are counted from Sunday as one. Not only Wednesday but from Wednesday on; earlier days are avoided so that a birth would not fall on Shabbat. Add the letter values of herayon: he 5, resh 200, yod 10, vav 6, final nun 50. -/
namespace Talmud.GestationOfTwoHundredSeventyOneDays
open Catalog

def paragraph1 : List String := ["לידי", "חלול", "שבת", "ברביעי", "ותו", "לא", "אימא", "מרביעי", "ואילך"]
def paragraph2 : List String := ["אמר", "מר", "זוטרא", "מאי", "טעמייהו", "דחסידים", "הראשונים", "דכתיב", "(רות", "ד׳:י״ג", ")", "ויתן", "[ה']", "לה", "הריון", "הריון", "בגימטריא", "מאתן", "ושבעים", "וחד", "הוו"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayCohabit (dayOfWeek : Nat) : Prop := 4 ≤ dayOfWeek

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 10).take 2 = ["מר", "זוטרא"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «mar-zutra» = true ∧
     (words.drop 3).take 6 = ["ברביעי", "ותו", "לא", "אימא", "מרביעי", "ואילך"]) ∧
    (mayCohabit 4 ∧ (d < 4 → ¬ mayCohabit d)) := by
  refine ⟨by decide, ?_⟩
  unfold mayCohabit
  omega

theorem consequence (h r y w n : Nat) :
    (inPassage «mar-zutra» = true ∧
     (words.drop 24).take 6 = ["הריון", "בגימטריא", "מאתן", "ושבעים", "וחד", "הוו"]) ∧
    (h = 5 → r = 200 → y = 10 → w = 6 → n = 50 → h + r + y + w + n = 271) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.GestationOfTwoHundredSeventyOneDays
