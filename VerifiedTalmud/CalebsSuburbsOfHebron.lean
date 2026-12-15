import VerifiedTalmud.Catalog
/-! 122b:2. The verse says he drove out the three sons of Anak, named in Joshua 15:14 as Sheshai, Ahiman and Talmai: one each, three. The flags mark that the land is the city’s suburbs (fields and villages) and that it is the city of refuge itself. Since Hebron was a city of refuge given to the Levites, Abaye says Caleb received the suburbs, as Joshua 21:12 states. -/
namespace Talmud.CalebsSuburbsOfHebron
open Catalog

def words : List String := ["כלב", "דכתיב", "(שופטים", "א,", "כ)", "ויתנו", "לכלב", "את", "חברון", "כאשר", "דבר", "משה", "ויורש", "משם", "את", "שלשה", "בני", "הענק", "חברון", "עיר", "מקלט", "הואי", "אמר", "אביי", "פרוורהא", "דכתיב", "(יהושע", "כא,", "יב)", "ואת", "שדה", "העיר", "ואת", "חצריה", "נתנו", "לכלב", "בן", "יפונה", "באחוזתו:"]

abbrev sonsOfAnak (sheshai ahiman talmai : Nat) : Nat := sheshai + ahiman + talmai
abbrev calebsPart (suburb cityOfRefuge : Bool) : Bool := suburb && !cityOfRefuge

def inPassage (p : Person) : Bool :=
  if p = «caleb» then decide ((words.drop 6).take 1 = ["לכלב"]) else
  if p = «moses» then decide ((words.drop 11).take 1 = ["משה"]) else
  if p = «abaye» then decide ((words.drop 23).take 1 = ["אביי"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «caleb» = true ∧
     inPassage «moses» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 12).take 6 = ["ויורש", "משם", "את", "שלשה", "בני", "הענק"]) ∧
    (a = 1 → b = 1 → c = 1 → sonsOfAnak a b c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold sonsOfAnak
  omega

theorem consequence (s c : Bool) :
    (inPassage «caleb» = true ∧
     inPassage «moses» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 22).take 3 = ["אמר", "אביי", "פרוורהא"]) ∧
    (calebsPart s c = true ↔ s = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

end Talmud.CalebsSuburbsOfHebron
