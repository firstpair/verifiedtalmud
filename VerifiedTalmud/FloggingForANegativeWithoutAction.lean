import VerifiedTalmud.Catalog
/-! 4:10:4. The first flag says the prohibition involves an action, the second that it is among the cases flogged without one. Cursing is a prohibition without an action, so there is no flogging. Rebbi Yose is taken to be Rebbi Yose bar Zevida, the project’s assumed identification. One who exchanges an offering and one who swears falsely violate prohibitions without action, yet are flogged. -/
namespace Talmud.FloggingForANegativeWithoutAction
open Catalog

def words : List String := ["הַמְקַלֵּל", "עַצְמוֹ", "וַחֲבֵירוֹ", "בְּכוּלָּן", "עוֹבֵר", "בְּלָאו.", "מָהוּ", "לִלְקוֹת.", "חֲבֵרַיָיא", "אָמְרֵי.", "אֵין", "לוֹקֶה.", "אֲמַר", "לוֹן", "רִבִּי", "יוֹסֵי.", "לָמָּה.", "שֶׁהוּא", "לֹא", "תַעֲשֶׂה", "שֶׁאֵין", "בּוֹ", "מַעֲשֶׂה.", "וַהֲרֵי", "הַמֵּמִיר", "וְהַנִּשְׁבָּע", "לַשֶׁקֶר", "לָאו", "שֶׁאֵין", "בּוֹ", "מַעֲשֶׂה", "הוּא."]

abbrev flogged (hasAction listedException : Bool) : Bool := hasAction || listedException

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 14).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 17).take 5 = ["שֶׁהוּא", "לֹא", "תַעֲשֶׂה", "שֶׁאֵין", "בּוֹ"]) ∧
    (flogged false false = false ∧ flogged true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 23).take 4 = ["וַהֲרֵי", "הַמֵּמִיר", "וְהַנִּשְׁבָּע", "לַשֶׁקֶר"]) ∧
    (flogged a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FloggingForANegativeWithoutAction
