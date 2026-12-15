import VerifiedTalmud.Catalog
/-! 19a:6–7. The flags mark a lasting colour and a mere liquid. Sikra is red dye, a lasting colour, so a bill written with it is valid; liquids are not. The flags mark writing with lead and with blacking. Rabbi Ḥiyya teaches lead, black and blacking are valid. Plain Rabbi Ḥanina, who taught the previous clause, is taken as rabbi-chanina-b-chama. -/
namespace Talmud.SikraAndLeadForTheBill
open Catalog

def paragraph6 : List String := ["גמ׳", "דיו", "דיותא", "סם", "סמא", "סיקרא", "אמר", "רבה", "בר", "בר", "חנה", "סקרתא", "שמה", "קומוס", "קומא", "קנקנתום", "אמר", "רבה", "בר", "[בר", "חנה", "אמר]", "שמואל", "חרתא", "דאושכפי:"]
def paragraph7 : List String := ["ובכל", "דבר", "שהוא", "מתקיים", "וכו':", "לאתויי", "מאי", "לאתויי", "הא", "דתני", "ר'", "חנינא", "כתבו", "במי", "טריא", "ואפצא", "כשר", "תני", "ר'", "חייא", "כתבו", "באבר", "בשחור", "ובשיחור", "כשר"]

def words : List String := paragraph6 ++ paragraph7
abbrev permanentInk (permanent liquid : Bool) : Bool := permanent && !liquid
abbrev validMark (lead blacking : Bool) : Bool := lead || blacking

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 7).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 22).take 1 = ["שמואל"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 36).take 1 = ["חנינא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 44).take 1 = ["חייא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 11).take 2 = ["סקרתא", "שמה"]) ∧
    (permanentInk true l = true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l b : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 45).take 5 = ["כתבו", "באבר", "בשחור", "ובשיחור", "כשר"]) ∧
    (validMark l b = false → l = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases b <;> decide

end Talmud.SikraAndLeadForTheBill
