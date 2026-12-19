import VerifiedTalmud.Catalog
/-! 6:1:1. Each other. Only grievance. -/
namespace Talmud.ArtisansMisleadOnlyGrievance
open Catalog

def words : List String := ["משנה:", "הַשּׂוֹכֵר", "אֶת", "הָאוּמָּנִין", "וְהִטְעוּ", "זֶה", "אֶת", "זֶה", "אֵין", "לָהֶם", "זֶה", "עַל", "זֶה", "אֶלָּא", "תַרְעוֹמֶת.", "שָׂכַר", "אֶת", "הַהַמָּר", "וְאֶת", "הַקַּדָּר", "פֳרֶייֹא", "פֳרֵין", "וַחֲלִילִין", "לַכַּלָּה", "אוֹ", "לַמֵּת", "פּוֹעֲלִין", "לְהַעֲלוֹת", "פִּשְׁתָּנוֹ", "מִן", "הַמִּשְׁרָה", "וְכָל", "דָּבָר", "שֶׁהוּא", "אָבֵד", "וְחָזְרוּ", "בָהֶן", "מָקוֹם", "שֶׁאֵין", "אָדָם", "שׂוֹכֵר", "עֲלֵיהֶן", "אוֹ", "מַטְעָן."]

abbrev claim4551 : Bool := false

theorem textualCase  :
    ((words.drop 1).take 7 = ["הַשּׂוֹכֵר", "אֶת", "הָאוּמָּנִין", "וְהִטְעוּ", "זֶה", "אֶת", "זֶה"]) ∧
    (claim4551 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 7 = ["אֵין", "לָהֶם", "זֶה", "עַל", "זֶה", "אֶלָּא", "תַרְעוֹמֶת."]) ∧
    (claim4551 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ArtisansMisleadOnlyGrievance
