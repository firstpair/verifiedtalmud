import VerifiedTalmud.Catalog
/-! 1:2:18. The verse permits designation for his son. The passage rejects the analogy. The model covers only these two relatives. -/
namespace Talmud.AllotmentToSonOnly
open Catalog

def words : List String := ["וְאִם", "לִבְנוֹ", "יִיעָדֶנָּה.", "לִבְנוֹ", "מְיַיעֲדָהּ.", "אֵינוֹ", "מְְיַיעֲדָהּ", "לְאָחִיו.", "וְיִיעֲדֶינָּהּ", "לְאָחִיו", "מִקַּל", "וָחוֹמֶר.", "מַה", "אִם", "הַבֶּן", "שֶׁאֵינוֹ", "קָם", "תַּחְתָּיו", "לַחֲלִיצָה", "וּלְיִיבּוּם", "הֲרֵי", "הוּא", "מְיָיעֲדָהּ", "לוֹ.", "אָחִיו", "שֶׁהוּא", "קָם", "תַּחְתָּיו", "לַחֲלִיצָה", "וּלְיִיבּוּם", "אֵינוֹ", "דִין", "שֶׁיָיעֲדֶינָּה", "לוֹ.", "לֹא.", "אִם", "אָמַרְתָּ", "בְּבֶן", "שֶׁהוּא", "קָם", "תַּחְתָּיו", "בִּשְׂדֵה", "אֲחוּזָה.", "תֹּאמַר", "בְּאָחִיו", "שֶׁאֵינוֹ", "קָם", "תַּחְתָּיו", "בִּשְׂדֵה", "אֲחוּזָה", "דִין", "הוּא", "שֶׁיָיעֲדֶנָּה", "לוֹ.", "תַּלְמוּד", "לוֹמַר", "וְאִם", "לִבְנוֹ", "יִיעָדֶנָּה.", "לִבְנוֹ", "הוּא", "מְיָיעֲדָהּ", "וְאֵינוֹ", "מְיָיעֲדָהּ", "לְאָחִיו."]

inductive Relative where
  | son
  | brother
def mayDesignate : Relative → Bool
  | .son => true
  | .brother => false

theorem textualCase  :
    ((words.drop 3).take 2 = ["לִבְנוֹ", "מְיַיעֲדָהּ."]) ∧
    (mayDesignate .son = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Relative) :
    ((words.drop 5).take 3 = ["אֵינוֹ", "מְְיַיעֲדָהּ", "לְאָחִיו."]) ∧
    (mayDesignate r = true ↔ r = .son) := by
  refine ⟨by decide, ?_⟩
  cases r <;> simp [mayDesignate]

end Talmud.AllotmentToSonOnly
