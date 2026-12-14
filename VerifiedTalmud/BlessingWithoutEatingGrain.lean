import VerifiedTalmud.Catalog
/-! 48a:6–7. He drank the cup he was given, was handed another, and blessed. An olive-bulk of grain. Drinking wine does not suffice, so Shimon ben Shataḥ acted on his own view. -/
namespace Talmud.BlessingWithoutEatingGrain
open Catalog

def paragraph6 : List String := ["יהבו", "ליה", "כסא", "לברוכי", "אמר", "היכי", "אבריך", "ברוך", "שאכל", "ינאי", "וחביריו", "משלו", "שתייה", "לההוא", "כסא", "יהבו", "ליה", "כסא", "אחרינא", "ובריך"]
def paragraph7 : List String := ["א\"ר", "אבא", "בריה", "דרב", "חייא", "בר", "אבא", "(א\"ר", "יוחנן)", "שמעון", "בן", "שטח", "דעבד", "לגרמיה", "הוא", "דעבד", "דהכי", "אמר", "ר'", "חייא", "בר", "אבא", "אר\"י", "לעולם", "אינו", "מוציא", "את", "הרבים", "ידי", "חובתן", "עד", "שיאכל", "כזית", "דגן"]

def words : List String := paragraph6 ++ paragraph7
abbrev ledGrace (ate drank : Bool) := ate || drank
abbrev discharges (ateOliveOfGrain drankWine : Bool) := ateOliveOfGrain

def inPassage (p : Person) : Bool :=
  if p = «yannai» then decide ((words.drop 8).take 3 = ["שאכל", "ינאי", "וחביריו"]) else
  if p = «shimon-b-shetach» then decide ((words.drop 29).take 4 = ["שמעון", "בן", "שטח", "דעבד"]) else
  if p = «rabbi-abba-b-r-hiyya-b-abba» then decide ((words.drop 21).take 4 = ["אבא", "בריה", "דרב", "חייא"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 37).take 5 = ["אמר", "ר'", "חייא", "בר", "אבא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «yannai» = true ∧
     inPassage «shimon-b-shetach» = true ∧
     inPassage «rabbi-abba-b-r-hiyya-b-abba» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 7).take 5 = ["ברוך", "שאכל", "ינאי", "וחביריו", "משלו"]) ∧
    (ledGrace false d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (g w : Bool) :
    (inPassage «yannai» = true ∧
     inPassage «shimon-b-shetach» = true ∧
     inPassage «rabbi-abba-b-r-hiyya-b-abba» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 43).take 11 = ["לעולם", "אינו", "מוציא", "את", "הרבים", "ידי", "חובתן", "עד", "שיאכל", "כזית", "דגן"]) ∧
    (discharges g w = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases w <;> decide

end Talmud.BlessingWithoutEatingGrain
