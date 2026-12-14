import VerifiedTalmud.Catalog
/-! 11:3:1–2. The first flag marks the vow; the second marks a gift left by abandonment rather than handed over to the poor. The poor tithe is given by acquisition and not abandoned, so the vow forbids it. -/
namespace Talmud.VowAgainstPeopleAndPoorTithe
open Catalog

def paragraph1 : List String := ["משנה:", "קוֹנָם", "שֶׁאֵינִי", "נֶהֱנָה", "לַּבִּרְיוֹת", "אֵינוֹ", "יָכוֹל", "לְהָפֵר", "וִיכוֹלָה", "הִיא", "לֵהָנוֹת", "בַּלֶּקֶט", "וּבַשִּׁכְחָה", "וּבַפֵּיאָה.", "קוֹנָם", "כֹּהֲנִים", "וּלְוִיִּים", "נֶהֱנִין", "לִי", "יִטְּלוּ", "עַל", "כָּרְחָהּ.", "כֹּהֲנִים", "אֵילּוּ", "וּלְוִיִּים", "אֵילּוּ", "נֶהֱנִין", "לִי", "יִטְּלוּ", "אֲחֵרִים."]
def paragraph2 : List String := ["הלכה:", "קוֹנָם", "שֶׁאֵינִי", "נֶהֱנָה", "לַּבִּרְיוֹת", "כול׳.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "כֵּינִי", "מַתְנִיתָא.", "וִיכוֹלָה", "הִיא", "לֵהָנוֹת", "בַּלֶּקֶט", "בַּשִּׁכְחָה", "וּבַפֵּיאָה.", "תַּנֵּי.", "וּבְמַעֲשֵׂר", "עָנִי.", "לֵית", "כָּאן", "מַעֲשֵׂר", "עָנִי.", "מַעֲשֵׂר", "עָנִי", "נִיתָּן", "בִּזְכִיָיה", "וְאֵילּוּ", "בַעֲזִיבָה."]

def words : List String := paragraph1 ++ paragraph2
abbrev mayTake (vowedOffPeople abandoned : Bool) : Bool := !vowedOffPeople || abandoned

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 38).take 1 = ["יוֹחָנָן."]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 5 = ["וִיכוֹלָה", "הִיא", "לֵהָנוֹת", "בַּלֶּקֶט", "וּבַשִּׁכְחָה"]) ∧
    (mayTake true a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 54).take 4 = ["מַעֲשֵׂר", "עָנִי", "נִיתָּן", "בִּזְכִיָיה"]) ∧
    (mayTake v false = false ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.VowAgainstPeopleAndPoorTithe
