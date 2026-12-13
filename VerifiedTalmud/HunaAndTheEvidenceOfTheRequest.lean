import VerifiedTalmud.Catalog
/-! 7:10:10. Suppose a request must distinguish the desired method whenever several are available. Adding a specification changes adequacy only when the addressee has alternatives. This models the reply about the woman’s many skills. If a redundant specification is allowed, the first request is compatible with both a single skill and several. No reconstruction of the number of alternatives from the adequacy of that request can work for both cases. -/
namespace Talmud.HunaAndTheEvidenceOfTheRequest
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "הוּנָא.", "קִרְיָיא", "מְסַיֵיעַ", "לְמָאן", "דְּאָמַר.", "אוֹב", "זֶה", "הַמַּעֲלֶה", "בִזְכוּרוֹן.", "מַה", "טַעֲמָא.", "קָסֳמִי", "נָא", "לִי", "בָּאוֹב", "וְהַעֲלִי", "נָא", "לִי", "אֵת", "אֲשֶׁר", "אוֹמַר", "אֵלָיִיךָ.", "מַה", "אַתְּ", "שְׁמַע", "מִינָּהּ.", "אָמַר", "רִבִּי", "מָנָא.", "מִיכָּן", "דַּהֲוָת", "יָדְעָה", "מִילִּין", "מִילִּין", "סַגִּין.", "מַאי", "כְדוֹן.", "וְהָיָה", "כְּאוֹב", "מֵאֶרֶץ", "קוֹלֵךְ."]

def compatible (specified alternatives : Bool) := !alternatives || specified

def inPassage (p : Person) : Bool :=
  if p = «rebbi-huna» then decide ((words.drop 1).take 2 = ["רִבִּי", "הוּנָא."]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rebbi-huna» = true ∧
     (words.drop 13).take 4 = ["קָסֳמִי", "נָא", "לִי", "בָּאוֹב"] ∧
     (words.drop 31).take 6 = ["מִיכָּן", "דַּהֲוָת", "יָדְעָה", "מִילִּין", "מִילִּין", "סַגִּין."]) ∧
    (compatible true a ≠ compatible false a ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rebbi-huna» = true ∧
     (words.drop 24).take 4 = ["מַה", "אַתְּ", "שְׁמַע", "מִינָּהּ."] ∧
     (words.drop 37).take 2 = ["מַאי", "כְדוֹן."] ∧
     (words.drop 39).take 4 = ["וְהָיָה", "כְּאוֹב", "מֵאֶרֶץ", "קוֹלֵךְ."]) ∧
    (¬ ∃ f : Bool → Bool, ∀ a, f (compatible true a) = a) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have e := (h false).symm.trans (h true); contradiction

end Talmud.HunaAndTheEvidenceOfTheRequest
