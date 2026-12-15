import VerifiedTalmud.Catalog
/-! 9:4:6–7. The flags mark sanctifying at the beginning and at the end. He rules strictly: one may not sanctify with it at either point. The flags mark this Shabbat and the next. Again strict: carrying is forbidden on both. -/
namespace Talmud.RestrictionsOnSquashAndAlleyway
open Catalog

def paragraph6 : List String := ["קֵרוּיָיה.", "דְּתַנִּינָן", "תַּמָּן", "קֵרוּיָה", "שֶׁהִטְבִּילָהּ", "בְּמַיִם", "שֶׁהֵן", "רְאוּיִין", "לְקַדֵּשׁ", "וכו׳.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "חוֹמָרִין.", "אֵין", "מְקַדְּשִׁין", "בָּהּ", "לֹא", "בַתְּחִילָּה", "וְלֹא", "בַסּוֹף."]
def paragraph7 : List String := ["מָבוֹי.", "דְּתַנִּינָן", "תַּמָּן", "וְכֵן", "מָבוֹי", "שֶׁנִּיטְּלָה", "קוֹרָתוֹ", "כו׳.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "חוֹמָרִין.", "אֲסוּרִין", "בֵּין", "בְּשַׁבָּת", "זוֹ", "בֵין", "בְּשַׁבָּת", "הַבָּאָה."]

def words : List String := paragraph6 ++ paragraph7
abbrev maySanctify (atStart atEnd : Bool) : Bool := !(atStart || atEnd)
abbrev alleyForbidden (thisShabbat nextShabbat : Bool) : Bool := thisShabbat || nextShabbat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 1 = ["יוֹחָנָן"]) else
  false

theorem textualCase (s e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 7 = ["אֵין", "מְקַדְּשִׁין", "בָּהּ", "לֹא", "בַתְּחִילָּה", "וְלֹא", "בַסּוֹף."]) ∧
    (maySanctify s e = true ↔ s = false ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases e <;> decide

theorem consequence (t n : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 33).take 7 = ["אֲסוּרִין", "בֵּין", "בְּשַׁבָּת", "זוֹ", "בֵין", "בְּשַׁבָּת", "הַבָּאָה."]) ∧
    (alleyForbidden t n = true ↔ t = true ∨ n = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases n <;> decide

end Talmud.RestrictionsOnSquashAndAlleyway
