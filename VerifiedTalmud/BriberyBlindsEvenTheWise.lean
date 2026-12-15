import VerifiedTalmud.Catalog
/-! 105a:15–16. The flags mark that the judge took a bribe and that it was worth only a peruta. Rabbi Abbahu says even so small a bribe blinds his eyes. The flags mark that he is a great sage and that he took a bribe. Even a great sage who takes a bribe will not leave the world without blindness of heart. -/
namespace Talmud.BriberyBlindsEvenTheWise
open Catalog

def paragraph15 : List String := ["אמר", "רבי", "אבהו", "בא", "וראה", "כמה", "סמויות", "עיניהן", "של", "מקבלי", "שוחד", "אדם", "חש", "בעיניו", "נותן", "ממון", "לרופא", "ספק", "מתרפא", "ספק", "אינו", "מתרפא", "והן", "נוטלין", "שוה", "פרוטה", "ומסמין", "עיניהן", "שנאמר", "(שמות", "כג,", "ח)", "כי", "השוחד", "יעור", "פקחים"]
def paragraph16 : List String := ["תנו", "רבנן", "(דברים", "טז,", "יט)", "כי", "השוחד", "יעור", "עיני", "חכמים", "קל", "וחומר", "לטפשין", "ויסלף", "דברי", "צדיקים", "קל", "וחומר", "לרשעים", "מידי", "טפשים", "ורשעים", "בני", "דינא", "נינהו", "אלא", "הכי", "קאמר", "כי", "השוחד", "יעור", "עיני", "חכמים", "אפילו", "חכם", "גדול", "ולוקח", "שוחד", "אינו", "נפטר", "מן", "העולם", "בלא", "סמיות", "הלב", "ויסלף", "דברי", "צדיקים"]

def words : List String := paragraph15 ++ paragraph16
abbrev blinds (tookBribe onlyAPeruta : Bool) : Bool := tookBribe
abbrev blindHeart (greatSage tookBribe : Bool) : Bool := tookBribe

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 2).take 1 = ["אבהו"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 22).take 6 = ["והן", "נוטלין", "שוה", "פרוטה", "ומסמין", "עיניהן"]) ∧
    (blinds t true = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 69).take 12 = ["אפילו", "חכם", "גדול", "ולוקח", "שוחד", "אינו", "נפטר", "מן", "העולם", "בלא", "סמיות", "הלב"]) ∧
    (blindHeart true t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.BriberyBlindsEvenTheWise
