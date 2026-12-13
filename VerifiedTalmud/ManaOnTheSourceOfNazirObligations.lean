import VerifiedTalmud.Catalog
/-! 9:1:6. Under the initial Torah-only threshold and Rabbi Mana’s wider one, a transmitted rule is the sole source that changes the liability test. This compares proposed thresholds for the case under discussion. The shared negative case is the one in which the obligations are merely rabbinic. This distinguishes that category from the transmitted rule. -/
namespace Talmud.ManaOnTheSourceOfNazirObligations
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹסֵי.", "עֶבֶד", "שֶׁאָמַר.", "הֲרֵינִי", "נָזִיר", "לִכְשֶׁאֵצֵא", "לְחֵירוּת.", "כּוֹפוֹ", "לִנְזִירוּת.", "עֶבֶד", "כּוֹפוֹ", "לִנְזִירוּת", "וְאֵינוֹ", "כוֹפֶה", "לֹא", "לִנְדָרִים", "וְלֹא", "לִשְׁבוּעוֹת.", "רִבִּי", "יִרְמְיָה", "בְעָא", "קוֹמֵי", "רִבִּי", "זְעִירָא.", "כְּפָפוֹ", "רַבּוֹ", "וְנִיטְמָא", "מָהוּ", "שֶׁיִּלָּקֶה.", "אוֹ", "אֵינוֹ", "אֶלָּא", "הֲלָכָה.", "מָה", "אֲנָן", "קַיָימִין.", "אִם", "בִּשֶׁנְּזִירוּתוֹ", "תוֹרָה", "וַהֲלָכָה", "יֵשׁ", "לָכוּף", "לוֹקֶה.", "אִם", "בְּשֶׁאֵילּוּ", "וָאֵילּוּ", "מִדִּבְרֵיהֶן", "לֹא", "יַלָּקֶה.", "אָמַר", "רִבִּי", "מָנָא.", "לוֹקִין", "עַל", "הַהֲלָכָה.", "אֶלָּא", "אָכֵן", "הוּא.", "אִם", "בִּשֶׁנְּזִירוּתוֹ", "הֲלָכָה", "וַהֲלָכָה", "יֵשׁ", "לָכוּף", "וְלוֹקֶה.", "אִם", "בְּשֶׁאֵילּוּ", "וָאֵילּוּ", "מִדִּבְרֵיהֶן", "לֹא", "יַלָּקֶה."]

inductive Origin where | torah | transmitted | rabbinic deriving DecidableEq
def initial (o : Origin) := decide (o = .torah)
def mana (o : Origin) := decide (o ≠ .rabbinic)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-mana-(ii)» then decide ((words.drop 52).take 2 = ["רִבִּי", "מָנָא."]) else
  if p = «rav-zera» then decide ((words.drop 24).take 2 = ["רִבִּי", "זְעִירָא."]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 20).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  false

theorem textualCase (o : Origin) :
    (inPassage «rabbi-mana-(ii)» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 38).take 7 = ["אִם", "בִּשֶׁנְּזִירוּתוֹ", "תוֹרָה", "וַהֲלָכָה", "יֵשׁ", "לָכוּף", "לוֹקֶה."] ∧
     (words.drop 51).take 6 = ["אָמַר", "רִבִּי", "מָנָא.", "לוֹקִין", "עַל", "הַהֲלָכָה."]) ∧
    (initial o ≠ mana o ↔ o = .transmitted) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Origin) :
    (inPassage «rabbi-mana-(ii)» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 60).take 7 = ["אִם", "בִּשֶׁנְּזִירוּתוֹ", "הֲלָכָה", "וַהֲלָכָה", "יֵשׁ", "לָכוּף", "וְלוֹקֶה."] ∧
     (words.drop 45).take 6 = ["אִם", "בְּשֶׁאֵילּוּ", "וָאֵילּוּ", "מִדִּבְרֵיהֶן", "לֹא", "יַלָּקֶה."]) ∧
    ((initial o = false ∧ mana o = false) ↔ o = .rabbinic) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ManaOnTheSourceOfNazirObligations
