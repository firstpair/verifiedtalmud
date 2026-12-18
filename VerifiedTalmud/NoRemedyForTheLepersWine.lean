import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 8:2:11. The first flag marks shaving at the Tent of Meeting; the second marks a man fit to enter there. A leper is not fit. Only one fit to come to the entrance of the Tent of Meeting. -/
namespace Talmud.NoRemedyForTheLepersWine
open Catalog

def words : List String := ["רִבִּי", "יַעֲקֹב", "דְּרוֹמִיָא", "בְּעָא", "קוֹמֵי", "רִבִּי", "יוֹסֵי.", "וְיַעֲשׂוּ", "לוֹ", "תַקָּנָה", "לְיֵינוֹ.", "אָמַר", "לֵיהּ.", "וְגִלַּח", "הַנָּזִיר", "פֶּתַח", "אֹהֶל", "מוֹעֵד.", "הָרָאוּי", "לָבוֹא", "אֶל", "פֶּתַח", "אֹהֶל", "מוֹעֵד.", "יָצָא", "זֶה", "שֶׁאֵינוֹ", "רָאוּי", "לָבוֹא", "אֶל", "אֹהֶל", "מוֹעֵד."]

abbrev validShaving (atTent fitToEnter : Bool) : Bool := atTent && fitToEnter

def inPassage (p : Person) : Bool :=
  if p = «rebbi-jacob-the-southerner» then decide ((words.drop 1).take 2 = ["יַעֲקֹב", "דְּרוֹמִיָא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 5).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (t : Bool) :
    (participant «rabbi-yose-b-zevida» = true) ∧
    ((inPassage «rebbi-jacob-the-southerner» = true ∧
     (words.drop 7).take 3 = ["וְיַעֲשׂוּ", "לוֹ", "תַקָּנָה"]) ∧
    (validShaving t false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (f : Bool) :
    (participant «rabbi-yose-b-zevida» = true) ∧
    ((inPassage «rebbi-jacob-the-southerner» = true ∧
     (words.drop 18).take 5 = ["הָרָאוּי", "לָבוֹא", "אֶל", "פֶּתַח", "אֹהֶל"]) ∧
    (validShaving true f = f ∧ validShaving false f = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.NoRemedyForTheLepersWine
