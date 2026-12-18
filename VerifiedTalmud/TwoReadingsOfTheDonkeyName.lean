import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 5:1:3. The first form is explained through the reference to Libyans. Keep both vocalized headwords distinct. The gloss repeats the borrowed term in a question and answers with the description of a donkey stallion. -/
namespace Talmud.TwoReadingsOfTheDonkeyName
open Catalog

def words : List String := ["לִיבְדְּקֵס.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "לִגְדֻּקָס.", "מָאן", "דָּמַר", "לִיבְדֻּקָס.", "עָל", "שֵׁם", "לוּבִים", "וְכוּשִׁים", "בְּמִצְעָדָיו.", "מָאן", "דְּמַר", "לִגְדֻּקָס.", "אַמְבַּטֵיס.", "מָהוּ", "אַמְבַּטֵיס.", "חֲמֹר", "סְלַק."]

abbrev gloss423 := words.drop 16


def participant (p : Person) : Bool :=
  if p = «daniel» then decide ((words.drop 10).take 3 = ["לוּבִים", "וְכוּשִׁים", "בְּמִצְעָדָיו."]) else
  false

theorem textualCase  :
    (participant «daniel» = true) ∧
    (((words.drop 0).take 5 = ["לִיבְדְּקֵס.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "לִגְדֻּקָס."] ∧
     (words.drop 8).take 5 = ["עָל", "שֵׁם", "לוּבִים", "וְכוּשִׁים", "בְּמִצְעָדָיו."]) ∧
    (words[0]? = some "לִיבְדְּקֵס." ∧ words[4]? = some "לִגְדֻּקָס." ∧ words[10]? = some "לוּבִים")) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «daniel» = true) ∧
    (((words.drop 16).take 5 = ["אַמְבַּטֵיס.", "מָהוּ", "אַמְבַּטֵיס.", "חֲמֹר", "סְלַק."]) ∧
    (gloss423[0]? = gloss423[2]? ∧ gloss423.drop 3 = ["חֲמֹר","סְלַק."])) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoReadingsOfTheDonkeyName
