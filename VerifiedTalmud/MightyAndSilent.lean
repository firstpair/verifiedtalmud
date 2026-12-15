import VerifiedTalmud.Catalog
/-! 56b:9–10. He cut the curtain with a sword and by a miracle blood oozed out. The flags mark cutting the curtain and the blood. Who is mighty and hard like You, hearing that wicked man’s blasphemy and keeping silent; the school of Rabbi Yishmael reads elim as ilmim, “the mute”. The flags mark might and hearing blasphemy. -/
namespace Talmud.MightyAndSilent
open Catalog

def paragraph9 : List String := ["מה", "עשה", "תפש", "זונה", "בידו", "ונכנס", "לבית", "קדשי", "הקדשים", "והציע", "ספר", "תורה", "ועבר", "עליה", "עבירה", "ונטל", "סייף", "וגידר", "את", "הפרוכת", "ונעשה", "נס", "והיה", "דם", "מבצבץ", "ויוצא", "וכסבור", "הרג", "את", "עצמו", "שנאמר", "(תהלים", "עד,", "ד)", "שאגו", "צורריך", "בקרב", "מועדיך", "שמו", "אותותם", "אותות"]
def paragraph10 : List String := ["אבא", "חנן", "אומר", "(תהלים", "פט,", "ט)", "מי", "כמוך", "חסין", "יה", "מי", "כמוך", "חסין", "וקשה", "שאתה", "שומע", "ניאוצו", "וגידופו", "של", "אותו", "רשע", "ושותק", "דבי", "רבי", "ישמעאל", "תנא", "(שמות", "טו,", "יא)", "מי", "כמוכה", "באלים", "ה'", "מי", "כמוכה", "באלמים"]

def words : List String := paragraph9 ++ paragraph10
abbrev seemedSlain (curtainCut bloodOozed : Bool) : Bool := curtainCut && bloodOozed
abbrev silentDespiteMight (mighty hearsBlasphemy : Bool) : Bool := mighty && hearsBlasphemy

def inPassage (p : Person) : Bool :=
  if p = «abba-hanan» then decide ((words.drop 41).take 2 = ["אבא", "חנן"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 64).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «abba-hanan» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 26).take 4 = ["וכסבור", "הרג", "את", "עצמו"]) ∧
    (seemedSlain true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (h : Bool) :
    (inPassage «abba-hanan» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 55).take 8 = ["שאתה", "שומע", "ניאוצו", "וגידופו", "של", "אותו", "רשע", "ושותק"]) ∧
    (silentDespiteMight true h = h ∧ silentDespiteMight false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.MightyAndSilent
