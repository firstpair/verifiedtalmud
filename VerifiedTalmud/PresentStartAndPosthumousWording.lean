import VerifiedTalmud.Catalog
/-! 7:3:1. Assume the stated death condition occurs. Compare the two present-start formulas with the initial three and the final mixed formula. Track the explicit instruction requiring ḥalitza and excluding levirate marriage after death. It singles out the combined wording even though that wording is outside the effective pair. -/
namespace Talmud.PresentStartAndPosthumousWording
open Catalog

def words : List String := ["משנה:", "זֶה", "גִּיטֵּיךְ", "אִם", "מַתִּי", "זֶה", "גִּיטֵּיךְ", "אִם", "מַתִּי", "מֵחוֹלִי", "זֶה", "זֶה", "גִּיטֵּךְ", "לְאַחַר", "מִיתָתִי", "לֹא", "אָמַר", "כְּלוּם.", "מֵהַיּוֹם", "אִם", "מַתִּי", "מֵעַכְשָׁיו", "אִם", "מַתִּי", "הֲרֵי", "זֶה", "גֵּט.", "מֵהַיּוֹם", "לְאַחַר", "מִיתָתִי", "אֵינוֹ", "גֵט", "וְאִם", "מֵת", "חוֹלֶצֶת", "וְלֹא", "מִתְיַבֶּמֶת."]

inductive Formula1059 where
  | bare | illness | afterDeath | todayIf | nowIf | todayAfter
  deriving DecidableEq
open Formula1059
abbrev effective1059 (f : Formula1059) := f = todayIf ∨ f = nowIf
abbrev special1059 (f : Formula1059) := f = todayAfter

theorem textualCase (f : Formula1059) :
    ((words.drop 11).take 7 = ["זֶה", "גִּיטֵּךְ", "לְאַחַר", "מִיתָתִי", "לֹא", "אָמַר", "כְּלוּם."] ∧
     (words.drop 18).take 9 = ["מֵהַיּוֹם", "אִם", "מַתִּי", "מֵעַכְשָׁיו", "אִם", "מַתִּי", "הֲרֵי", "זֶה", "גֵּט."]) ∧
    (¬ effective1059 f ↔ f = bare ∨ f = illness ∨ f = afterDeath ∨ f = todayAfter) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    ((words.drop 27).take 10 = ["מֵהַיּוֹם", "לְאַחַר", "מִיתָתִי", "אֵינוֹ", "גֵט", "וְאִם", "מֵת", "חוֹלֶצֶת", "וְלֹא", "מִתְיַבֶּמֶת."]) ∧
    (special1059 todayAfter ∧ ¬ effective1059 todayAfter ∧ ¬ special1059 afterDeath) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PresentStartAndPosthumousWording
