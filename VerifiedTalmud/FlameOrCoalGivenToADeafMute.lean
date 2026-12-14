import VerifiedTalmud.Catalog
/-! 22b:8–9. The first flag selects Rabbi Yoḥanan’s view; the second says a flame was handed over; the third that kindling and a lamp were handed over as well. Reish Lakish, in Ḥizkiyya’s name, limits the exemption to a coal, so a flame brings liability. Rabbi Yoḥanan exempts even a flame, since the deaf-mute’s handling causes the damage; liability arises only when the fuel and a lamp were also handed over. -/
namespace Talmud.FlameOrCoalGivenToADeafMute
open Catalog

def paragraph8 : List String := ["הא", "אתמר", "עלה", "אמר", "ריש", "לקיש", "משמיה", "דחזקיה", "לא", "שנו", "אלא", "כשמסר", "לו", "גחלת", "וליבה", "אבל", "מסר", "לו", "שלהבת", "חייב", "מאי", "טעמא", "ברי", "היזיקא"]
def paragraph9 : List String := ["ורבי", "יוחנן", "אמר", "אפילו", "שלהבת", "פטור", "קסבר", "צבתא", "דחרש", "קא", "גרים", "לא", "מיחייב", "עד", "דמסר", "ליה", "גווזא", "סילתא", "ושרגא"]

def words : List String := paragraph8 ++ paragraph9
abbrev liableForSentFire (johananView gaveFlame gaveFuel : Bool) : Bool := if johananView then gaveFuel else gaveFlame || gaveFuel

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 4 = ["אמר", "ריש", "לקיש", "משמיה"]) else
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 6).take 3 = ["משמיה", "דחזקיה", "לא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 24).take 4 = ["ורבי", "יוחנן", "אמר", "אפילו"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 5 = ["אבל", "מסר", "לו", "שלהבת", "חייב"]) ∧
    (liableForSentFire false true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 24).take 6 = ["ורבי", "יוחנן", "אמר", "אפילו", "שלהבת", "פטור"]) ∧
    (liableForSentFire true true g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.FlameOrCoalGivenToADeafMute
