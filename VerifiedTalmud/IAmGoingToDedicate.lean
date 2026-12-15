import VerifiedTalmud.Catalog
/-! 8:3:2. The first flag marks that only dedication is meant, the second that the wording urges the owner on. There is no slaughtering here, only setting apart. It was stated to urge him on, though only dedication is meant. -/
namespace Talmud.IAmGoingToDedicate
open Catalog

def words : List String := ["הלכה:", "אָמַר", "רִבִּי", "יוֹחָנָן.", "לֵית", "כָּאן", "הֲרֵינִי", "שׁוֹחֵט.", "אֶלָּא", "הֲרֵינִי", "מַפְרִישׁ.", "וְלָמָּה", "תְנִינָתָהּ.", "הֲרֵינִי", "שׁוֹחֵט.", "בִּשְׁבִיל", "לְזַרְזוֹ."]

abbrev wordingStated (onlyDedicationMeant toUrge : Bool) : Bool := !onlyDedicationMeant || toUrge

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 3 = ["אָמַר", "רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 3 = ["לֵית", "כָּאן", "הֲרֵינִי"]) ∧
    (wordingStated true u = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 2 = ["וְלָמָּה", "תְנִינָתָהּ."]) ∧
    (wordingStated true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IAmGoingToDedicate
