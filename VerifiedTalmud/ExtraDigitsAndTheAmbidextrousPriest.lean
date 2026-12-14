import VerifiedTalmud.Catalog
/-! 45b:3–4. He had six on each hand and each foot, twenty-four in all. Rabbi Yose doubts that Rabbi Tarfon’s blessing proves his fitness; the count is what is modeled. The flags mark a left-handed priest, an ambidextrous one, and the ruling of Rabbi. A left-handed priest is unfit; the ambidextrous one is unfit for Rabbi and fit for the Sages. -/
namespace Talmud.ExtraDigitsAndTheAmbidextrousPriest
open Catalog

def paragraph3 : List String := ["תניא", "א\"ר", "יהודה", "מעשה", "באדם", "אחד", "שבא", "לפני", "רבי", "טרפון", "יתר", "בידיו", "וברגליו", "שש", "ושש", "עשרים", "וארבע", "אמר", "לו", "כמותך", "ירבה", "בישראל", "אמר", "לו", "ר'", "יוסי", "משם", "ראיה", "כך", "אמר", "לו", "כמותך", "יתמעטו", "ממזירי", "ונתיני", "מישראל:"]
def paragraph4 : List String := ["השולט", "בשתי", "ידיו:", "ת\"ר", "איטר", "בין", "ביד", "בין", "ברגל", "פסול", "השולט", "בשתי", "ידיו", "רבי", "פוסל", "וחכמים", "מכשירין", "מר", "סבר", "כחישותא", "אתחלא", "בימין", "ומר", "סבר", "בריותא", "אתחלא", "בשמאל:"]

def words : List String := paragraph3 ++ paragraph4
abbrev digits (perHand perFoot : Nat) : Nat := 2 * perHand + 2 * perFoot
abbrev fitPriest (leftHanded ambidextrous rabbiView : Bool) := !leftHanded && (!ambidextrous || !rabbiView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["יהודה", "מעשה"]) else
  if p = «rabbi-tarfon» then decide ((words.drop 8).take 2 = ["רבי", "טרפון"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 25).take 3 = ["יוסי", "משם", "ראיה"]) else
  if p = «rabi» then decide ((words.drop 49).take 2 = ["רבי", "פוסל"]) else
  false

theorem textualCase (h f : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 13).take 4 = ["שש", "ושש", "עשרים", "וארבע"]) ∧
    (digits 6 6 = 24 ∧ digits h f = 2 * h + 2 * f) := by
  refine ⟨by decide, ?_⟩
  unfold digits
  omega

theorem consequence (a r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 46).take 7 = ["השולט", "בשתי", "ידיו", "רבי", "פוסל", "וחכמים", "מכשירין"]) ∧
    (fitPriest true a r = false ∧ fitPriest false true r = !r) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

end Talmud.ExtraDigitsAndTheAmbidextrousPriest
