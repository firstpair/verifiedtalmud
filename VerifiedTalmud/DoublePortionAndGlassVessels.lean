import VerifiedTalmud.Catalog
/-! 15a:10–11. The word mishneh, double, appears in both verses: double inheritance for the righteous and double destruction for the wicked. The first flag selects the reading that Aḥer, Elisha ben Abuya, reports from Rabbi Akiva; the second marks a broken vessel. Rabbi Meir’s own reading, that words of Torah are lost as easily as glass, leaves no remedy once broken. Both rabbis are abbreviated in the Hebrew and are not linked. -/
namespace Talmud.DoublePortionAndGlassVessels
open Catalog

def paragraph10 : List String := ["אמר", "רב", "משרשיא", "מאי", "קראה", "גבי", "צדיקים", "כתיב", "(ישעיהו", "סא,", "ז)", "לכן", "בארצם", "משנה", "יירשו", "גבי", "רשעים", "כתיב", "(ירמיהו", "יז,", "יח)", "ומשנה", "שברון", "שברם"]
def paragraph11 : List String := ["שאל", "אחר", "את", "ר\"מ", "לאחר", "שיצא", "לתרבות", "רעה", "מאי", "דכתיב", "(איוב", "כח,", "יז)", "לא", "יערכנה", "זהב", "וזכוכית", "ותמורתה", "כלי", "פז", "אמר", "לו", "אלו", "דברי", "תורה", "שקשין", "לקנותן", "ככלי", "זהב", "וכלי", "פז", "ונוחין", "לאבדן", "ככלי", "זכוכית", "אמר", "לו", "ר\"ע", "רבך", "לא", "אמר", "כך", "אלא", "מה", "כלי", "זהב", "וכלי", "זכוכית", "אע\"פ", "שנשברו", "יש", "להם", "תקנה", "אף", "ת\"ח", "אע\"פ", "שסרח", "יש", "לו", "תקנה", "אמר", "לו", "אף", "אתה", "חזור", "בך", "אמר", "לו", "כבר", "שמעתי", "מאחורי", "הפרגוד", "שובו", "בנים", "שובבים", "חוץ", "מאחר"]

def words : List String := paragraph10 ++ paragraph11
abbrev doubled (portion : Nat) : Nat := 2 * portion
abbrev remedy (akivaReading broken : Bool) : Bool := akivaReading || !broken

def inPassage (p : Person) : Bool :=
  if p = «rav-mesharshiya» then decide ((words.drop 2).take 1 = ["משרשיא"]) else
  if p = «elisha-ben-abuya» then decide ((words.drop 25).take 1 = ["אחר"]) else
  false

theorem textualCase (r w : Nat) :
    (inPassage «rav-mesharshiya» = true ∧
     inPassage «elisha-ben-abuya» = true ∧
     (words.drop 11).take 4 = ["לכן", "בארצם", "משנה", "יירשו"] ∧
     (words.drop 21).take 3 = ["ומשנה", "שברון", "שברם"]) ∧
    (r = 2 * 1 → w = 2 * 1 → r = w ∧ r = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b : Bool) :
    (inPassage «rav-mesharshiya» = true ∧
     inPassage «elisha-ben-abuya» = true ∧
     (words.drop 46).take 7 = ["אלו", "דברי", "תורה", "שקשין", "לקנותן", "ככלי", "זהב"] ∧
     (words.drop 73).take 4 = ["שנשברו", "יש", "להם", "תקנה"]) ∧
    (remedy true b = true ∧ remedy false true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.DoublePortionAndGlassVessels
