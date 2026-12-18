import VerifiedTalmud.Catalog
/-! 6:9:3. Read the glosses as historical claims of intended use in the dispute between Yose and Meir in paragraph 1. The model makes no claim of efficacy. Restrict the range to the three glosses and give the corresponding object in each case. -/
namespace Talmud.ThreeObjectsAndTheirReportedPurposes
open Catalog

def words : List String := ["יוֹצְאִין", "בְּבֵיצַת", "הַחַרְגּוֹל.", "טָב", "לְאוּדְנָא.", "וּבְשֵׁן", "שֶׁלְּשׁוּעָל.", "טָב", "לְשִׁינָּה.", "וּבְמַסְמֵר", "הַצָּלוּב", "טָב", "לְעַבָּבִיתָא."]

def context6s9p1 : List String := ["משנה:", "הַבָּנִים", "יוֹצְאִין", "בִּקְשָׁרִים", "וּבְנֵי", "מְלָכִים", "בַּזּוּגִין", "וְכָל", "אָדָם", "אֶלָּא", "שֶׁדִּיבְּרוּ", "חֲכָמִים", "בַּהוֹוֶה:", "יוֹצְאִין", "בְּבֵיצַת", "הַחַרְגּוֹל", "וּבְשֵׁן", "שֶׁל", "שׁוּעָל", "וּבְמַסְמֵר", "הַצָּלוּב", "מִשּׁוּם", "רְפוּאָה", "דִּבְרֵי", "רֵבִּי", "יוֹסֵי.", "וְרִבִּי", "מֵאִיר", "אוֹסֵר", "בַּחוֹל", "מִשּׁוּם", "דַּרְכֵי", "הָאֱמוֹרִי:"]
inductive Object1814 where | egg | tooth | nail deriving DecidableEq
inductive Purpose1814 where | ear | sleep | swelling deriving DecidableEq
abbrev assigned1814 : Object1814 → Purpose1814 | .egg => .ear | .tooth => .sleep | .nail => .swelling
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((context6s9p1.drop 24).take 2 = ["רֵבִּי", "יוֹסֵי."]) else
  if p = «rabbi-meir» then decide ((context6s9p1.drop 26).take 2 = ["וְרִבִּי", "מֵאִיר"]) else
  false

theorem textualCase (a b : Object1814) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 5 = ["יוֹצְאִין", "בְּבֵיצַת", "הַחַרְגּוֹל.", "טָב", "לְאוּדְנָא."] ∧
     (words.drop 5).take 4 = ["וּבְשֵׁן", "שֶׁלְּשׁוּעָל.", "טָב", "לְשִׁינָּה."] ∧
     (words.drop 9).take 4 = ["וּבְמַסְמֵר", "הַצָּלוּב", "טָב", "לְעַבָּבִיתָא."]) ∧
    (assigned1814 a = assigned1814 b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (p : Purpose1814) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 2 = ["טָב", "לְאוּדְנָא."] ∧
     (words.drop 7).take 2 = ["טָב", "לְשִׁינָּה."] ∧
     (words.drop 11).take 2 = ["טָב", "לְעַבָּבִיתָא."]) ∧
    (∃ a, assigned1814 a = p) := by
  refine ⟨by decide, ?_⟩
  cases p
  · exact ⟨.egg,rfl⟩
  · exact ⟨.tooth,rfl⟩
  · exact ⟨.nail,rfl⟩

end Talmud.ThreeObjectsAndTheirReportedPurposes
