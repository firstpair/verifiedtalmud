import VerifiedTalmud.Catalog
/-! 25b:5–6. The flags record that the item is impure through a zav and that it is a small earthenware flask, which is impure through a creeping animal though pure for a zav. The second flag records that “garment or leather” is said of both the creeping animal and the corpse. -/
namespace Talmud.MatFromCreepingAnimalAndCorpse
open Catalog

def paragraph5 : List String := ["א\"ל", "כבר", "רמא", "ניהליה", "ר\"נ", "בר", "זכריה", "לאביי", "וא\"ל", "אביי", "תנא", "ממפץ", "בשרץ", "מייתי", "לה", "וה\"ק", "מפץ", "בשרץ", "מניין", "ודין", "הוא", "ומה", "פכין", "קטנים", "שטהורים", "בזב", "טמאין", "בשרץ", "מפץ", "שטמא", "בזב", "אינו", "דין", "שיהא", "טמא", "בשרץ"]
def paragraph6 : List String := ["אלא", "מפץ", "במת", "מניין", "נאמר", "(ויקרא", "יא,", "לב)", "בגד", "ועור", "בשרץ", "ונאמר", "(במדבר", "לא,", "כ)", "בגד", "ועור", "במת", "מה", "בגד", "ועור", "האמור", "בשרץ", "מפץ", "טמא", "בו", "אף", "בגד", "ועור", "האמור", "במת", "מפץ", "טמא", "בו"]

def words : List String := paragraph5 ++ paragraph6
abbrev sheretzImpure (impureByZav smallFlask : Bool) := impureByZav || smallFlask
abbrev corpseImpure (bySheretz sameWords : Bool) := bySheretz && sameWords

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 9).take 3 = ["אביי", "תנא", "ממפץ"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 28).take 8 = ["מפץ", "שטמא", "בזב", "אינו", "דין", "שיהא", "טמא", "בשרץ"]) ∧
    (sheretzImpure true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f w : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 54).take 8 = ["מה", "בגד", "ועור", "האמור", "בשרץ", "מפץ", "טמא", "בו"]) ∧
    (corpseImpure (sheretzImpure true f) w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases w <;> decide

end Talmud.MatFromCreepingAnimalAndCorpse
