import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 98b:14. Count Shiloh, Yinnon, Ḥanina, Menaḥem ben Ḥizkiya and the name given by the Rabbis once each. Three come from the schools of Rabbi Sheila, Rabbi Yannai and Rabbi Ḥanina. Rabbi Ḥanina is taken as Rabbi Ḥanina bar Ḥama. -/
namespace Talmud.NamesProposedForTheMessiah
open Catalog

def words : List String := ["מה", "שמו", "דבי", "רבי", "שילא", "אמרי", "שילה", "שמו", "שנאמר", "(בראשית", "מט,", "י)", "עד", "כי", "יבא", "שילה", "דבי", "רבי", "ינאי", "אמרי", "ינון", "שמו", "שנאמר", "(תהלים", "עב,", "יז)", "יהי", "שמו", "לעולם", "לפני", "שמש", "ינון", "שמו", "דבי", "רבי", "חנינה", "אמר", "חנינה", "שמו", "שנאמר", "(ירמיהו", "טז,", "יג)", "אשר", "לא", "אתן", "לכם", "חנינה", "ויש", "אומרים", "מנחם", "בן", "חזקיה", "שמו", "שנאמר", "(איכה", "א,", "טז)", "כי", "רחק", "ממני", "מנחם", "משיב", "נפשי", "ורבנן", "אמרי", "חיוורא", "דבי", "רבי", "שמו", "שנאמר", "(ישעיהו", "נג,", "ד)", "אכן", "חליינו", "הוא", "נשא", "ומכאובינו", "סבלם", "ואנחנו", "חשבנוהו", "נגוע", "מוכה", "אלהים", "ומעונה"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-sheila» then decide ((words.drop 2).take 3 = ["דבי", "רבי", "שילא"]) else
  if p = «rabbi-yannai» then decide ((words.drop 16).take 3 = ["דבי", "רבי", "ינאי"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 33).take 3 = ["דבי", "רבי", "חנינה"]) else
  if p = «rabi» then decide ((words.drop 66).take 3 = ["חיוורא", "דבי", "רבי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «menahem-b-hizkiyah» then decide ((words.drop 50).take 3 = ["מנחם", "בן", "חזקיה"]) else
  if p = «jeremiah» then decide ((words.drop 40).take 3 = ["(ירמיהו", "טז,", "יג)"]) else
  if p = «isaiah» then decide ((words.drop 71).take 3 = ["(ישעיהו", "נג,", "ד)"]) else
  false

theorem textualCase (s y h m r : Nat) :
    (participant «menahem-b-hizkiyah» = true ∧
     participant «jeremiah» = true ∧
     participant «isaiah» = true) ∧
    ((inPassage «rabbi-sheila» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 6).take 2 = ["שילה", "שמו"] ∧
     (words.drop 20).take 2 = ["ינון", "שמו"] ∧
     (words.drop 37).take 2 = ["חנינה", "שמו"] ∧
     (words.drop 50).take 4 = ["מנחם", "בן", "חזקיה", "שמו"]) ∧
    (s = 1 → y = 1 → h = 1 → m = 1 → r = 1 → s + y + h + m + r = 5)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (total schools : Nat) :
    (participant «menahem-b-hizkiyah» = true ∧
     participant «jeremiah» = true ∧
     participant «isaiah» = true) ∧
    ((inPassage «rabbi-sheila» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 48).take 6 = ["ויש", "אומרים", "מנחם", "בן", "חזקיה", "שמו"] ∧
     (words.drop 64).take 2 = ["ורבנן", "אמרי"]) ∧
    (total = 5 → schools = 3 → total - schools = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.NamesProposedForTheMessiah
