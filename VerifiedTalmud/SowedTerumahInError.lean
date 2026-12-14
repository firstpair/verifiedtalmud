import VerifiedTalmud.Catalog
/-! 9:1:3–4. The flags mark others having known of the sowing and his claim of intent. Only if no one else knew is he believed, since the mouth that forbade is the mouth that permits. The flags mark heave that is itself only rabbinic and a sowing in error. The fine is a rabbinic fence, and one does not make a fence for a fence. Rebbi Benjamin bar Gidul, who asks, has no catalog entry. -/
namespace Talmud.SowedTerumahInError
open Catalog

def paragraph3 : List String := ["רִבִּי", "שְׁמוּאֵל", "בַּר", "אֶבוּדַימִי", "בָּעֵי.", "מַהוּ", "שֶׁיְּהֵא", "נֶאֱמָן", "לוֹמַר", "מֵזִיד", "הָיִיתִי.", "וְאָמְרוּ", "לוֹ", "אִם", "כְּשֶׁהָיוּ", "אֲחֵרִים", "מַכִּירִין", "לֹא", "כָּל", "הִימֶּנּוּ", "וְאִם", "לָאו", "הַפֶּה", "שֶׁאָסַר", "הוּא", "הַפֶּה", "שֶׁהִתִּיר."]
def paragraph4 : List String := ["רִבִּי", "בִּנְיָמִן", "בַּר", "גִּידּוּל", "בָּעֵי", "זָרַע", "תְּרוּמַת", "כַּרְשִׁינִין", "זָרַע", "תְּרוּמַת", "חוּצָּה", "לָאָרֶֶץ.", "וְאָמְרוּ", "לוֹ", "גְּזֵירָה", "הִיא", "וְאֵין", "גְּזֵירָה", "לִגְזֵירָה."]

def words : List String := paragraph3 ++ paragraph4
abbrev trustedForIntent (othersKnew claimsIntent : Bool) := claimsIntent && !othersKnew
abbrev fined (rabbinicTerumah sownInError : Bool) := sownInError && !rabbinicTerumah

def inPassage (p : Person) : Bool :=
  if p = «rebbi-samuel-b-eudaimon» then decide ((words.drop 0).take 4 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "אֶבוּדַימִי"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rebbi-samuel-b-eudaimon» = true ∧
     (words.drop 20).take 6 = ["וְאִם", "לָאו", "הַפֶּה", "שֶׁאָסַר", "הוּא", "הַפֶּה"]) ∧
    (trustedForIntent k true = true ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (s : Bool) :
    (inPassage «rebbi-samuel-b-eudaimon» = true ∧
     (words.drop 39).take 6 = ["וְאָמְרוּ", "לוֹ", "גְּזֵירָה", "הִיא", "וְאֵין", "גְּזֵירָה"]) ∧
    (fined true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SowedTerumahInError
