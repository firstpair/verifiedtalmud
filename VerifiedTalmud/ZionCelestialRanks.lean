import VerifiedTalmud.Catalog
/-! 32b:15–16. Count thirty subdivisions at each of the five levels in the reply to Zion. Reading each myriad as ten thousand gives this total within the homily. -/
namespace Talmud.ZionCelestialRanks
open Catalog

def paragraph15 : List String := ["(ישעיהו", "מט,", "יד)", "ותאמר", "ציון", "עזבני", "ה'", "וה'", "שכחני", "היינו", "עזובה", "היינו", "שכוחה", "אמר", "ר\"ל", "אמרה", "כנסת", "ישראל", "לפני", "הקב\"ה", "רבש\"ע", "אדם", "נושא", "אשה", "על", "אשתו", "ראשונה", "זוכר", "מעשה", "הראשונה", "אתה", "עזבתני", "ושכחתני"]
def paragraph16 : List String := ["אמר", "לה", "הקב\"ה", "בתי", "י\"ב", "מזלות", "בראתי", "ברקיע", "ועל", "כל", "מזל", "ומזל", "בראתי", "לו", "שלשים", "חיל", "ועל", "כל", "חיל", "וחיל", "בראתי", "לו", "שלשים", "לגיון", "ועל", "כל", "לגיון", "ולגיון", "בראתי", "לו", "שלשים", "רהטון", "ועל", "כל", "רהטון", "ורהטון", "בראתי", "לו", "שלשים", "קרטון", "ועל", "כל", "קרטון", "וקרטון", "בראתי", "לו", "שלשים", "גסטרא", "ועל", "כל", "גסטרא", "וגסטרא", "תליתי", "בו", "שלש", "מאות", "וששים", "וחמשה", "אלפי", "רבוא", "כוכבים", "כנגד", "ימות", "החמה", "וכולן", "לא", "בראתי", "אלא", "בשבילך", "ואת", "אמרת", "עזבתני", "ושכחתני"]

def words : List String := paragraph15 ++ paragraph16
def garrisons : Nat := 12 * 30 ^ 5
def starsPerGarrison : Nat := 365 * 1000 * 10000

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 14).take 1 = ["ר\"ל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 13).take 2 = ["אמר", "ר\"ל"] ∧
     (words.drop 37).take 2 = ["י\"ב", "מזלות"] ∧
     (words.drop 79).take 2 = ["שלשים", "גסטרא"]) ∧
    (garrisons = 291600000) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 87).take 7 = ["שלש", "מאות", "וששים", "וחמשה", "אלפי", "רבוא", "כוכבים"]) ∧
    (garrisons * starsPerGarrison = 1064340000000000000) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZionCelestialRanks
