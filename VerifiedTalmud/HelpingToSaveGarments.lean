import VerifiedTalmud.Catalog
/-! 16:5:3. Allow a rescuer to wear garments owned or borrowed. The stated custom of lending supplies the latter route without a change of ownership. Assume each rescuer can wear all eighteen items in the cited opinion and that enough garments are available. Count the original rescuer once. This is a capacity model, independent of the permission to return. -/
namespace Talmud.HelpingToSaveGarments
open Catalog

def words : List String := ["וְאוֹמֵר", "לַאֲחֵרִים", "בּוֹאוּ", "וְהַצִּילוּ", "עִמִּי.", "שֶׁכֵּן", "דַּרְכָּן", "לְהַשְׁאִיל", "כֵּלִים", "בַּשַּׁבָּת."]
def context16s5p1 : List String := ["משנה:", "וּלְשָׁם", "הוּא", "מוֹצִיא", "אֶת", "כָּל", "כְּלֵי", "תַשְׁמִישׁוֹ", "וְלוֹבֵשׁ", "כָּל", "מַה", "שֶּׁהוּא", "יָכוֹל", "לִלְבּוֹשׁ", "וְעוֹטֵף", "כָּל", "מַה", "שֶּׁהוּא", "יָכוֹל", "לַעֲטוֹף.", "רִבִּי", "יוֹסֵי", "אוֹמֵר", "שְׁמוֹנָה", "עָשָׂר", "כֵּלִים.", "וְחוֹזֵר", "וְלוֹבֵשׁ", "וּמוֹצִיא", "וְאוֹמֵר", "לַאֲחֵרִים", "בּוֹאוּ", "וְהַצִּילוּ", "עִמִּי:"]


def capacity (helpers trips : Nat) := 18 * (helpers + 1) * trips
def canHelp (own loan : Bool) := own || loan

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((context16s5p1.drop 20).take 6 = ["רִבִּי", "יוֹסֵי", "אוֹמֵר", "שְׁמוֹנָה", "עָשָׂר", "כֵּלִים."]) else
  false

theorem lending (o : Bool) :
    ((context16s5p1.drop 26).take 8 = ["וְחוֹזֵר", "וְלוֹבֵשׁ", "וּמוֹצִיא", "וְאוֹמֵר", "לַאֲחֵרִים", "בּוֹאוּ", "וְהַצִּילוּ", "עִמִּי:"] ∧
     (words.drop 0).take 5 = ["וְאוֹמֵר", "לַאֲחֵרִים", "בּוֹאוּ", "וְהַצִּילוּ", "עִמִּי."] ∧
     (words.drop 5).take 5 = ["שֶׁכֵּן", "דַּרְכָּן", "לְהַשְׁאִיל", "כֵּלִים", "בַּשַּׁבָּת."]) ∧
    (canHelp o true ≠ canHelp o false ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem oneTrip (h k : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (context16s5p1.drop 26).take 8 = ["וְחוֹזֵר", "וְלוֹבֵשׁ", "וּמוֹצִיא", "וְאוֹמֵר", "לַאֲחֵרִים", "בּוֹאוּ", "וְהַצִּילוּ", "עִמִּי:"] ∧
     (words.drop 0).take 5 = ["וְאוֹמֵר", "לַאֲחֵרִים", "בּוֹאוּ", "וְהַצִּילוּ", "עִמִּי."]) ∧
    (capacity (h+k) 1 = capacity h 1 + 18*k ∧ capacity h 1 = capacity 0 (h+1)) := by
  refine ⟨by decide, ?_⟩
  simp [capacity] <;> omega

end Talmud.HelpingToSaveGarments
