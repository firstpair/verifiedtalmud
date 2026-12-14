import VerifiedTalmud.Catalog
/-! 19b:1–4. The first flag selects the first tanna’s rule that partial awareness counts; Rabbi Shimon denies it. Rabbi Yoḥanan lets doubtful awareness count; Reish Lakish assigns the ruling to Rabbi Yishmael, who needs no prior awareness. -/
namespace Talmud.PartialAndDoubtfulAwareness
open Catalog

def paragraph1 : List String := ["ואפילו", "בקמייתא", "ממה", "נפשך", "טמא", "הוא", "אמר", "רבא", "הכא", "במאי", "עסקינן", "כגון", "שהלך", "בראשון", "ובשעה", "שהלך", "בשני", "שכח", "שהלך", "בראשון", "דהויא", "ליה", "מקצת", "ידיעה"]
def paragraph2 : List String := ["ובהא", "קא", "מיפלגי", "תנא", "קמא", "סבר", "אמרינן", "מקצת", "ידיעה", "ככל", "ידיעה", "ורבי", "שמעון", "סבר", "לא", "אמרינן", "מקצת", "ידיעה", "ככל", "ידיעה"]
def paragraph3 : List String := ["הלך", "בראשון", "ונכנס", "הזה", "ושנה", "וטבל", "חזר", "והלך", "בשני", "ונכנס", "חייב", "ורבי", "שמעון", "פוטר", "ואמאי", "חייב", "ספק", "ידיעה", "הוא"]
def paragraph4 : List String := ["אמר", "רבי", "יוחנן", "כאן", "עשו", "ספק", "ידיעה", "כידיעה", "וריש", "לקיש", "אמר", "הא", "מני", "רבי", "ישמעאל", "היא", "דאמר", "לא", "בעינן", "ידיעה", "בתחלה:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev liable (partialCounts partialAwareness : Bool) := partialCounts && partialAwareness
abbrev liableInDoubt (doubtCounts needsPriorAwareness : Bool) := doubtCounts || !needsPriorAwareness

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 6).take 3 = ["אמר", "רבא", "הכא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 35).take 3 = ["ורבי", "שמעון", "סבר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 63).take 4 = ["אמר", "רבי", "יוחנן", "כאן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 71).take 3 = ["וריש", "לקיש", "אמר"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 76).take 3 = ["רבי", "ישמעאל", "היא"]) else
  false

theorem textualCase (c a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 27).take 8 = ["תנא", "קמא", "סבר", "אמרינן", "מקצת", "ידיעה", "ככל", "ידיעה"]) ∧
    (liable c a = true ↔ c = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

theorem consequence (d n : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 66).take 5 = ["כאן", "עשו", "ספק", "ידיעה", "כידיעה"]) ∧
    (liableInDoubt d n = false ↔ d = false ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases n <;> decide

end Talmud.PartialAndDoubtfulAwareness
