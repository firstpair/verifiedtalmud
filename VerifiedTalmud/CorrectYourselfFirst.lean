import VerifiedTalmud.Catalog
/-! 60b:3. The first flag says the public objects, the second that the tree overhangs the public domain. Once he saw the public objected he had it cut. The Sage is Rabbi Yannai per the English; the Hebrew here does not name him. The first flag says one has first corrected himself, the second that the other is at fault. Reish Lakish reads “gather yourselves together”: adorn yourself, and then adorn others. -/
namespace Talmud.CorrectYourselfFirst
open Catalog

def words : List String := ["מעיקרא", "מאי", "סבר", "ולבסוף", "מאי", "סבר", "מעיקרא", "סבר", "ניחא", "להו", "לבני", "רה\"ר", "דיתבי", "בטוליה", "כיון", "דחזא", "דקא", "מעכבי", "שדר", "קצייה", "ולימא", "ליה", "זיל", "קוץ", "דידך", "והדר", "אקוץ", "דידי", "משום", "דריש", "לקיש", "דאמר", "(צפניה", "ב,", "א)", "התקוששו", "וקושו", "קשוט", "עצמך", "ואח\"כ", "קשוט", "אחרים:"]

abbrev mustCut (publicObjects overhangs : Bool) : Bool := publicObjects && overhangs
abbrev mayRebuke (correctedSelf otherAtFault : Bool) : Bool := correctedSelf && otherAtFault

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 29).take 2 = ["דריש", "לקיש"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 14).take 6 = ["כיון", "דחזא", "דקא", "מעכבי", "שדר", "קצייה"]) ∧
    (mustCut true o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 35).take 4 = ["התקוששו", "וקושו", "קשוט", "עצמך"]) ∧
    (mayRebuke c true = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CorrectYourselfFirst
