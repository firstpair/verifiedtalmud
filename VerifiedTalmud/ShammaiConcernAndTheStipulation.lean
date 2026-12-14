import VerifiedTalmud.Catalog
/-! 2:4:4–6. The reason given is that he may forget and treat the produce as unconsecrated. Saying only “from now” leaves a mixed drink, and saying only “when it is drunk” means that what was drunk was unconsecrated. Paragraph 6, on kinds of impurity, is quoted but not modeled. -/
namespace Talmud.ShammaiConcernAndTheStipulation
open Catalog

def paragraph4 : List String := ["מַה", "טַעֲמָא", "דְשַׁמַּי", "שֶׁמָּא", "יִשְׁכַּח", "וְיַעֲשֶׂה", "אוֹתָהּ", "חוּלִין."]
def paragraph5 : List String := ["מַה", "נָן", "קַיָימִין.", "אִם", "בְּאוֹמֵר", "מִכְּבָר", "מַשְׁקֶה", "מְעוּרָב", "הוּא.", "וְאִם", "בְּאוֹמֵר", "לִכְשֶׁיִּשָּׁתֶה", "לְמַפְרֵיעַה", "חוּלֵי", "שָׁתֵי.", "אֶלָּא", "כִּי", "נָן", "קַיָימִין", "בְּאוֹמֵר", "מִכְּבָר", "לִכְשֶׁיִּשָּׁתֶה."]
def paragraph6 : List String := ["בִּטְמֵאִין", "טָמֵא", "מֵת", "שֶׁאֵין", "כְּלִי", "חֶרֶשׂ", "מִיטָּמֵא", "מֵאֲחוֹרָיו.", "אֲבָל", "בִּטְמֵאִין", "טוּמְאַת", "זִיבָה", "שֶׁהַזָּב", "מִיטַּמֵּא", "בְּהֶסֵּט", "לֹא", "בְּדָא.", "בְּשֶׁאֵין", "אֶחָד", "מְעָרֶה", "אֲבָל", "אִם", "יֵשׁ", "אֶחָד", "מְעָרֶה", "אֲפִילוּ", "טְמֵאִים", "טוּמְאַת", "זִיבָה."]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev concern (mightForget wouldTreatAsProfane : Bool) := mightForget && wouldTreatAsProfane
abbrev workable (fromNow whenDrunk : Bool) := fromNow && whenDrunk

def inPassage (p : Person) : Bool :=
  if p = «shammai» then decide ((words.drop 2).take 1 = ["דְשַׁמַּי"]) else
  false

theorem textualCase (f w : Bool) :
    (inPassage «shammai» = true ∧
     (words.drop 3).take 5 = ["שֶׁמָּא", "יִשְׁכַּח", "וְיַעֲשֶׂה", "אוֹתָהּ", "חוּלִין."]) ∧
    (concern f w = true ↔ f = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases w <;> decide

theorem consequence (a b : Bool) :
    (inPassage «shammai» = true ∧
     (words.drop 23).take 7 = ["אֶלָּא", "כִּי", "נָן", "קַיָימִין", "בְּאוֹמֵר", "מִכְּבָר", "לִכְשֶׁיִּשָּׁתֶה."] ∧
     (words.drop 30).take 3 = ["בִּטְמֵאִין", "טָמֵא", "מֵת"]) ∧
    (workable a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ShammaiConcernAndTheStipulation
