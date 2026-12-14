import VerifiedTalmud.Catalog
/-! 40a:23–24. The flags mark a protruding lower jaw, a protruding upper lip, and Rabbi’s view. The Sages ruled a protruding lower jaw a blemish (Rabban Gamliel, abbreviated in the text, asked them). With the flags as above: they disagree only where the upper lip protrudes; Rabbi calls it a blemish and they do not. A protruding lower jaw is a blemish for all. -/
namespace Talmud.LowerJawProtruding
open Catalog

def paragraph23 : List String := ["מתני׳", "ומעשה", "שהלחי", "התחתון", "עודף", "על", "העליון", "ושאל", "ר\"ג", "לחכמים", "ואמרו", "הרי", "זה", "מום:"]
def paragraph24 : List String := ["גמ׳", "מאי", "תנא", "דקתני", "ומעשה", "משום", "דתנן", "פיו", "דומה", "לחזיר", "ופליגי", "רבנן", "עליה", "דרבי", "וקאמרינן", "כי", "פליגי", "רבנן", "עליה", "דרבי", "בשפתו", "עליונה", "עודפת", "על", "התחתונה", "אבל", "שהתחתונה", "עודפת", "על", "העליונה", "הרי", "זה", "מום"]

def words : List String := paragraph23 ++ paragraph24
abbrev jawBlemish (lowerProtrudes upperProtrudes rabbiView : Bool) := lowerProtrudes || (upperProtrudes && rabbiView)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 26).take 2 = ["עליה", "דרבי"]) else
  false

theorem textualCase (u r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 2).take 5 = ["שהלחי", "התחתון", "עודף", "על", "העליון"]) ∧
    (jawBlemish true u r = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases r <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 34).take 5 = ["בשפתו", "עליונה", "עודפת", "על", "התחתונה"]) ∧
    (jawBlemish false true true = true ∧ jawBlemish false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LowerJawProtruding
