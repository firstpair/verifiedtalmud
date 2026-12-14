import VerifiedTalmud.Catalog
/-! 4:4:4. Hours are counted from midnight with sunset at 18; they must be home while it is still day. Two things: the time of the festival and the added day. -/
namespace Talmud.HomeByDaylightOnTheNewYear
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "חִיָיה", "בַּר", "בָּא.", "רִבִּי", "יוֹחָנָן", "מְפַקֵּד", "לְאִילֵּין", "דִּכְנִישָׁא", "דִכִיפְרָא.", "סַבֻין", "מְטוּל", "ומֵיעוּל", "עַד", "דּוּ", "אִימָמָא", "וְאַתּוּן", "מַדְכִּרִין", "זְמַנּוֹ", "וְעִיבּוּרוֹ."]

abbrev homeInTime (returnHour sunsetHour : Nat) : Bool := decide (returnHour < sunsetHour)
abbrev mentions (itsTime itsAddition : Bool) : Nat := (if itsTime then 1 else 0) + (if itsAddition then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 0).take 5 = ["אָמַר", "רִבִּי", "חִיָיה", "בַּר", "בָּא."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 3 = ["רִבִּי", "יוֹחָנָן", "מְפַקֵּד"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 6 = ["סַבֻין", "מְטוּל", "ומֵיעוּל", "עַד", "דּוּ", "אִימָמָא"]) ∧
    (homeInTime 17 18 = true ∧ homeInTime 18 18 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 17).take 4 = ["וְאַתּוּן", "מַדְכִּרִין", "זְמַנּוֹ", "וְעִיבּוּרוֹ."]) ∧
    (mentions true true = 2 ∧ mentions true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HomeByDaylightOnTheNewYear
