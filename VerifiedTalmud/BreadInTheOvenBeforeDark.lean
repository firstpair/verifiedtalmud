import VerifiedTalmud.Catalog
/-! 1:10:1. The first flag marks a crust forming while it is still day. The anonymous mishna requires only that; the second and third flags (requiring the bottom crust, and its forming) are then irrelevant when the second is false. Rebbi Eliezer requires that the bottom crust form as well. needsBottom marks his view; with a top crust but no bottom crust he forbids, the first view permits. -/
namespace Talmud.BreadInTheOvenBeforeDark
open Catalog

def words : List String := ["משנה:", "אֵין", "צוֹלִין", "בָּשָׁר", "בָּצָל", "וּבֵיצָה", "אֶלָּא", "כְּדֵי", "שֶׁיִּצּוֹלוּ", "מִבְּעוֹד", "יוֹם.", "אֵין", "נוֹתְנִין", "אֶת", "הַפַּת", "לַתַּנּוּר", "עִם", "חֲשֵׁיכָה", "וְלֹא", "חֲרָרָה", "עַל", "גַּבֵּי", "גֶחָלִים", "אֶלָּא", "כְּדֵי", "שֶׁיִּקְרְמוּ", "פָנֶיהָ.", "רִבִּי", "אֱלִיעֶזֶר", "אוֹמֵר", "כְּדֵי", "שֶׁיִּקְרוֹם", "הַתַּחְתּוֹן", "שֶׁלָּהּ:"]

abbrev mayPut (crustBeforeDark : Bool) (needBottom bottomCrust : Bool) : Bool := crustBeforeDark && (!needBottom || bottomCrust)
abbrev needsBottom (p : Person) : Bool := decide (p = «rabbi-eliezer-b-hyrcanus»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 27).take 3 = ["רִבִּי", "אֱלִיעֶזֶר", "אוֹמֵר"]) else
  false

theorem textualCase (c n b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 23).take 4 = ["אֶלָּא", "כְּדֵי", "שֶׁיִּקְרְמוּ", "פָנֶיהָ."]) ∧
    (mayPut c n b = true ↔ (c = true ∧ (n = false ∨ b = true))) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases n <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 27).take 7 = ["רִבִּי", "אֱלִיעֶזֶר", "אוֹמֵר", "כְּדֵי", "שֶׁיִּקְרוֹם", "הַתַּחְתּוֹן", "שֶׁלָּהּ:"]) ∧
    (mayPut true (needsBottom «rabbi-eliezer-b-hyrcanus») false = false ∧ mayPut true (needsBottom «rabbi-eliezer-b-hyrcanus») true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BreadInTheOvenBeforeDark
