import VerifiedTalmud.Catalog
/-! 4a:2–3. The analogy is told in the name of Rabbi Yosei bar Avin, and some say Rabbi Yosei bar Zevida. Rabbi Yosei bar Avin is identified with rebbi-yose-b-rebbu-abun, the Amora Yose son of Abun; this identification is assumed. The first flag says he knew of a sin, the second that his atonement came at twilight, in doubt. As with one who brought atonement at twilight, the doubt about the atonement does not oblige a provisional guilt offering; only a sin with no atonement does. -/
namespace Talmud.SumakhosTwilightAnalogy
open Catalog

def paragraph2 : List String := ["אמר", "ר'", "יוסי", "בר", "אבין", "ואיתימא", "רבי", "יוסי", "בר", "זבידא", "משל", "דסומכוס", "למה", "הדבר", "דומה", "לאדם", "שהביא", "כפרתו", "בין", "השמשות", "ספק", "מבעו\"י", "נתכפר", "לו", "ספק", "משחשכה", "נתכפר", "לו", "שאין", "מביא", "אשם", "תלוי"]
def paragraph3 : List String := ["ולא", "מבעיא", "למ\"ד", "ב\"ד", "מביאין", "דלא", "אפרסמא", "מלתא", "אלא", "אפילו", "למ\"ד", "צבור", "מביאין", "דמפרסמא", "מלתא", "והוו", "אמרינן", "ליה", "דהכא", "בספק", "מבעוד", "יום", "ספק", "משחשכה", "אי", "שאיל", "לא", "אשכח", "אינש", "דמשייליה:"]

def words : List String := paragraph2 ++ paragraph3
abbrev attributedTo (p : Person) : Bool := decide (p = «rebbi-yose-b-rebbu-abun») || decide (p = «rabbi-yose-b-zevida»)
abbrev mustBringProvisional (knewOfSin atonedInDoubt : Bool) : Bool := knewOfSin && !atonedInDoubt

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 1).take 4 = ["ר'", "יוסי", "בר", "אבין"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 6).take 4 = ["רבי", "יוסי", "בר", "זבידא"]) else
  if p = «sumkhos» then decide ((words.drop 11).take 1 = ["דסומכוס"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 0).take 12 = ["אמר", "ר'", "יוסי", "בר", "אבין", "ואיתימא", "רבי", "יוסי", "בר", "זבידא", "משל", "דסומכוס"]) ∧
    (attributedTo «rebbi-yose-b-rebbu-abun» = true ∧ attributedTo «rabbi-yose-b-zevida» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 56).take 5 = ["אי", "שאיל", "לא", "אשכח", "אינש"]) ∧
    (mustBringProvisional k true = false ∧ mustBringProvisional true false = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.SumakhosTwilightAnalogy
