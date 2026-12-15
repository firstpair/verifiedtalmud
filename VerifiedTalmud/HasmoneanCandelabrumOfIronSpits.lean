import VerifiedTalmud.Catalog
/-! 43a:15–16. Material 0 is iron spits covered with tin, 1 silver, 2 gold, by growing wealth. Three stages in all, so the last stage is gold. The first flag marks that the lamp was of iron spits, the second that it was of wood. Rabbi Yosei bar Yehuda took it to be of wood; the Rabbis answer it was iron spits, so it proves nothing about wood. -/
namespace Talmud.HasmoneanCandelabrumOfIronSpits
open Catalog

def paragraph15 : List String := ["רבי", "יוסי", "בר", "יהודה", "אומר", "אף", "של", "עץ", "לא", "יעשה", "כדרך", "שעשו", "בית", "חשמונאי"]
def paragraph16 : List String := ["אמרו", "לו", "משם", "ראיה", "שפודין", "של", "ברזל", "היו", "וחופין", "בבעץ", "העשירו", "עשאום", "של", "כסף", "חזרו", "והעשירו", "עשאום", "של", "זהב"]

def words : List String := paragraph15 ++ paragraph16
abbrev material (wealth : Nat) : Nat := if wealth = 0 then 0 else if wealth = 1 then 1 else 2
abbrev woodProof (spitsOfIron : Bool) (madeOfWood : Bool) : Bool := madeOfWood && !spitsOfIron

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 0).take 4 = ["רבי", "יוסי", "בר", "יהודה"]) else
  false

theorem textualCase (w : Nat) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 24).take 9 = ["העשירו", "עשאום", "של", "כסף", "חזרו", "והעשירו", "עשאום", "של", "זהב"]) ∧
    (w = 2 → material w = 2) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 18).take 4 = ["שפודין", "של", "ברזל", "היו"]) ∧
    (woodProof true m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.HasmoneanCandelabrumOfIronSpits
