import VerifiedTalmud.Catalog
/-! 104b:17–18. The flags mark that it follows the majority of the animal and that the majority of its own limb is outside. Rabbi Elazar (the Amora Rabbi Elazar ben Pedat) asks which rule applies. outside counts the parts that left of total parts. If a majority of the animal is outside, the inside cannot also be a majority, so the animal’s majority is not set aside. -/
namespace Talmud.MinorityOfALimbOutside
open Catalog

def paragraph17 : List String := ["בעי", "רבי", "אלעזר", "פרים", "הנשרפים", "ושעירים", "הנשרפים", "שיצא", "רובו", "במיעוט", "אבר", "מהו", "הך", "מיעוטא", "דאבר", "בתר", "רובא", "שדינן", "ליה", "והא", "לא", "נפקא", "ליה", "או", "דלמא", "בתר", "רובא", "דבהמה", "שדינן"]
def paragraph18 : List String := ["פשיטא", "דלא", "שבקינן", "רובא", "דבהמה", "ואזלינן", "בתר", "רובא", "דאברים", "אלא", "שיצא", "חציו", "ברוב", "אבר", "האי", "מיעוטא", "דאבר"]

def words : List String := paragraph17 ++ paragraph18
abbrev countedOutside (followAnimal limbMajorityOut : Bool) : Bool := followAnimal || limbMajorityOut
abbrev isMajority (part total : Nat) : Prop := 2 * part > total

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 4 = ["בעי", "רבי", "אלעזר", "פרים"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 25).take 4 = ["בתר", "רובא", "דבהמה", "שדינן"]) ∧
    (countedOutside true l = true ∧ countedOutside false false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (outside total : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 30).take 4 = ["דלא", "שבקינן", "רובא", "דבהמה"]) ∧
    (outside ≤ total → isMajority outside total → ¬ isMajority (total - outside) total) := by
  refine ⟨by decide, ?_⟩
  unfold isMajority
  omega

end Talmud.MinorityOfALimbOutside
