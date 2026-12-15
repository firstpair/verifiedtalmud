import VerifiedTalmud.Catalog
/-! 53b:9–10. The first flag marks her phrase about the eagles flying to their nests, the second her phrase about the ladle floating like a ship. In the house of Rabbi Yehuda HaNasi the maidservant spoke in riddles: the eagles flying to their nests meant that the Sages should rise and go. The flags are as before. Letting the ladle float in the jug like a ship sailing in the sea meant that they should sit, so then they do not rise. -/
namespace Talmud.TheMaidservantsSignalsInRabbisHouse
open Catalog

def paragraph9 : List String := ["אמהתא", "דבי", "רבי", "כי", "הוה", "משתעיא", "בלשון", "חכמה", "אמרה", "הכי", "עלת", "נקפת", "בכד", "ידאון", "נישריא", "לקיניהון"]
def paragraph10 : List String := ["וכד", "הוה", "בעי", "דליתבון", "הוה", "אמרה", "להו", "יעדי", "בתר", "חברתה", "מינה", "ותתקפי", "עלת", "בכד", "כאילפא", "דאזלא", "בימא"]

def words : List String := paragraph9 ++ paragraph10
abbrev rabbisRise (eaglesPhrase shipPhrase : Bool) : Bool := eaglesPhrase && !shipPhrase

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 2).take 1 = ["רבי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 13).take 3 = ["ידאון", "נישריא", "לקיניהון"]) ∧
    (rabbisRise true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 30).take 3 = ["כאילפא", "דאזלא", "בימא"]) ∧
    (rabbisRise e true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheMaidservantsSignalsInRabbisHouse
