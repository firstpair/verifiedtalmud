import VerifiedTalmud.Catalog
/-! 49b:12–13. Rav Pappa and Rav Huna son of Rav Yehoshua are named, with the Rabbis. Rabbi Shimon ben Elazar is cited for honey. Rav Naḥman’s rule is followed by two alternatives introduced by “some say.” Plain Rav Naḥman is taken as Rav Naḥman bar Yaakov. -/
namespace Talmud.ExposedBrineAndHoney
open Catalog

def paragraph12 : List String := ["אמר", "ליה", "אודי", "לי", "מיהת", "בציר", "דהא", "רב", "פפא", "ורב", "הונא", "בריה", "דרב", "יהושע", "ורבנן", "כי", "הוה", "להו", "גילויא", "שדו", "ליה", "בציר", "אמר", "ליה", "אודי", "לי", "מיהא", "בדבש", "דרבי", "שמעון", "בן", "אלעזר", "קאי", "כוותיה", "דתניא", "וכן", "היה", "ר\"ש", "בן", "אלעזר", "אוסר", "בדבש"]
def paragraph13 : List String := ["אמר", "רב", "נחמן", "חלב", "העשוי", "ככובע", "אינו", "סותם", "היכא", "אמרי", "לה", "חיטי", "דכרכשא", "ואמרי", "לה", "טרפשא", "דליבא"]

def words : List String := paragraph12 ++ paragraph13
abbrev discardedBrine (p : Person) : Bool := if p = «rav-pappa» then true else if p = «rav-huna-b-r-yehoshua» then true else false

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 7).take 2 = ["רב", "פפא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 9).take 5 = ["ורב", "הונא", "בריה", "דרב", "יהושע"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 29).take 3 = ["שמעון", "בן", "אלעזר"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 43).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 15).take 7 = ["כי", "הוה", "להו", "גילויא", "שדו", "ליה", "בציר"]) ∧
    (discardedBrine «rav-pappa» = true ∧ discardedBrine «rav-huna-b-r-yehoshua» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 45).take 5 = ["חלב", "העשוי", "ככובע", "אינו", "סותם"] ∧
     (words.drop 55).take 4 = ["ואמרי", "לה", "טרפשא", "דליבא"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ExposedBrineAndHoney
