import VerifiedTalmud.Catalog
import VerifiedTalmud.PitDepthAndTwoPrimaryCases
/-! 10a:3–4, 10a:13–14, 10a:21. Fix its particular handover cases and compare only two features. Pit bears the stated handover liability while fire can move to cause damage. Apply Rav Pappa’s restriction to death, on which Rabbi agrees. For a one-handbreadth addition to a pit, crossing the threshold is equivalent to starting at nine. Leave nonfatal injuries separate. Rav Sheshet proposes an additional bundle. Fix that the fire spread and vary whether it would have spread without the addition. The reply divides straightforward necessity from redundancy. -/
namespace Talmud.FirePitsAndTheLastContribution
open Catalog

def paragraph3 : List String := ["חומר", "באש", "מבבור", "וחומר", "בבור", "מבאש"]
def paragraph4 : List String := ["חומר", "בבור", "מבאש", "שתחילת", "עשייתו", "לנזק", "מסרו", "לחרש", "שוטה", "וקטן", "חייב", "משא\"כ", "באש", "חומר", "באש", "מבבור", "שהאש", "דרכה", "לילך", "ולהזיק", "ומועדת", "לאכול", "בין", "דבר", "הראוי", "לה", "ובין", "דבר", "שאינו", "ראוי", "לה", "מה", "שאין", "כן", "בבור"]
def paragraph13 : List String := ["הכשרתי", "במקצת", "נזקו:"]
def paragraph14 : List String := ["תנו", "רבנן", "הכשרתי", "מקצת", "נזקו", "חבתי", "בתשלומי", "נזקו", "כהכשר", "כל", "נזקו", "כיצד", "החופר", "בור", "תשעה", "ובא", "אחר", "והשלימו", "לעשרה", "האחרון", "חייב"]
def paragraph21 : List String := ["היכי", "דמי"]
def context10ap15 : List String := ["ודלא", "כרבי", "דתניא", "החופר", "בור", "תשעה", "ובא", "אחר", "והשלימו", "לעשרה", "אחרון", "חייב", "רבי", "אומר", "אחר", "אחרון", "למיתה", "אחר", "שניהם", "לנזקין"]
def context10ap16 : List String := ["רב", "פפא", "אמר", "למיתה", "ודברי", "הכל"]
def context10ap20 : List String := ["מתקיף", "לה", "רב", "ששת", "והא", "איכא", "מרבה", "בחבילה"]
def context10bp1 : List String := ["אי", "דבלאו", "איהו", "לא", "אזלא", "פשיטא", "אלא", "דבלאו", "איהו", "אזלא", "מאי", "קא", "עביד"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph13 ++ paragraph14 ++ paragraph21

def handoverLiability (pit : Bool) := pit
def spreads (pit : Bool) := !pit
def tipped (prior added : Nat) :=
  ¬ PitDepthAndTwoPrimaryCases.fatalDepth prior ∧ PitDepthAndTwoPrimaryCases.fatalDepth (prior+added)
def necessary (before after : Bool) := !before && after

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((context10ap15.drop 12).take 2 = ["רבי", "אומר"]) else
  if p = «rav-pappa» then decide ((context10ap16.drop 0).take 3 = ["רב", "פפא", "אמר"]) else
  if p = «rav-sheshet» then decide ((context10ap20.drop 2).take 2 = ["רב", "ששת"]) else
  false

theorem crossing (pit : Bool) :
    ((words.drop 0).take 6 = ["חומר", "באש", "מבבור", "וחומר", "בבור", "מבאש"] ∧
     (words.drop 12).take 7 = ["מסרו", "לחרש", "שוטה", "וקטן", "חייב", "משא\"כ", "באש"] ∧
     (words.drop 22).take 4 = ["שהאש", "דרכה", "לילך", "ולהזיק"]) ∧
    (handoverLiability pit ≠ spreads pit ∧ handoverLiability true = true ∧ spreads false = true) := by
  refine ⟨by decide, ?_⟩
  cases pit <;> decide

theorem lastHandbreadth (depth : Nat) :
    (inPassage «rabi» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 41).take 3 = ["הכשרתי", "במקצת", "נזקו:"] ∧
     (words.drop 56).take 9 = ["החופר", "בור", "תשעה", "ובא", "אחר", "והשלימו", "לעשרה", "האחרון", "חייב"]) ∧
    ((tipped depth 1 ↔ depth = 9)) := by
  refine ⟨by decide, ?_⟩
  unfold tipped PitDepthAndTwoPrimaryCases.fatalDepth
  omega

theorem extraFuel (already : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (context10bp1.drop 0).take 6 = ["אי", "דבלאו", "איהו", "לא", "אזלא", "פשיטא"] ∧
     (context10bp1.drop 6).take 7 = ["אלא", "דבלאו", "איהו", "אזלא", "מאי", "קא", "עביד"] ∧
     (words.drop 65).take 2 = ["היכי", "דמי"]) ∧
    ((necessary already true = true ↔ already = false) ∧ necessary already false = false) := by
  refine ⟨by decide, ?_⟩
  cases already <;> decide

end Talmud.FirePitsAndTheLastContribution
