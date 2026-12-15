import VerifiedTalmud.Catalog
/-! 24a:22–23. The flags mark that Beit Shammai’s view covers the firstborn and that it covers disqualified consecrated animals. Both rulings could follow Beit Shammai only if it covers both. The flags mark sanctity from the womb and a blemish. A firstborn’s sanctity comes from the womb and survives the blemish; other consecrated animals have no such source. -/
namespace Talmud.HisdaAndBeitShammaiOnFirstborn
open Catalog

def paragraph22 : List String := ["ורב", "חסדא", "לוקמה", "אידי", "ואידי", "כב\"ש"]
def paragraph23 : List String := ["דלמא", "כי", "אמרי", "ב\"ש", "בבכור", "דקדושתיה", "מרחם", "אבל", "פסולי", "המוקדשין", "לא"]

def words : List String := paragraph22 ++ paragraph23
abbrev bothByShammai (firstbornRule disqualifiedRule : Bool) : Bool := firstbornRule && disqualifiedRule
abbrev sanctityStays (fromWomb blemished : Bool) : Bool := fromWomb || !blemished

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 1 = ["חסדא"]) else
  false

theorem textualCase (f d : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 5 = ["ורב", "חסדא", "לוקמה", "אידי", "ואידי"]) ∧
    (bothByShammai f d = true → d = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases d <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 10).take 3 = ["בבכור", "דקדושתיה", "מרחם"]) ∧
    (sanctityStays f true = true → f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.HisdaAndBeitShammaiOnFirstborn
