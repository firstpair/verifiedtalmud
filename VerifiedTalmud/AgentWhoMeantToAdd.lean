import VerifiedTalmud.Catalog
/-! 4:4:4. The flags mark that the agent did the same thing and that he had the same intent. The rulings conflict only if the intent was also the same. The flags mark that the agent intended to give more than the owner wished and that he deviated. Intending less, his heave stands; intending more, it does not. -/
namespace Talmud.AgentWhoMeantToAdd
open Catalog

def words : List String := ["הָכָא", "אַתְּ", "מַר", "תְּרוּמָתוֹ", "תְרוּמָה.", "וָכָא", "אַתְּ", "אָמַר", "אֵין", "תְּרוּמָתוֹ", "תְרוּמָה.", "אָמַר", "רִבִּי", "חֲנִינָה", "בְּרֵיהּ", "דְּרִבִי", "הִלֵּל", "כָּאן", "בְּמִתְכַּוֵּין", "לִפְחוֹת", "כָּאן", "בְּמִתְכַּוֵּין", "לְהוֹסִיף."]

abbrev contradiction (sameAct sameIntent : Bool) : Bool := sameAct && sameIntent
abbrev validHeave (intendedToAdd deviated : Bool) : Bool := !(intendedToAdd && deviated)

def inPassage (p : Person) : Bool :=
  if p = «hanina-son-of-rabbi-hillel» then decide ((words.drop 11).take 6 = ["אָמַר", "רִבִּי", "חֲנִינָה", "בְּרֵיהּ", "דְּרִבִי", "הִלֵּל"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «hanina-son-of-rabbi-hillel» = true ∧
     (words.drop 0).take 4 = ["הָכָא", "אַתְּ", "מַר", "תְּרוּמָתוֹ"]) ∧
    (contradiction true false = false ∧ contradiction true true = true ∧ contradiction false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (d : Bool) :
    (inPassage «hanina-son-of-rabbi-hillel» = true ∧
     (words.drop 17).take 5 = ["כָּאן", "בְּמִתְכַּוֵּין", "לִפְחוֹת", "כָּאן", "בְּמִתְכַּוֵּין"]) ∧
    (validHeave true true = false ∧ validHeave false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.AgentWhoMeantToAdd
