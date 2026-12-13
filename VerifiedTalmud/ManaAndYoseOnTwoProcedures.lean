import VerifiedTalmud.Catalog
/-! 3:6:6. Rabbi Mana and Rabbi Yose bar Avun put the dispute on opposite procedures. In either comparison, exactly one report describes a disagreement. The reports differ over the location of disagreement. Neither procedure receives unanimous permission in one report and unanimous prohibition in the other. The speakers of the two opinions remain unassigned. -/
namespace Talmud.ManaAndYoseOnTwoProcedures
open Catalog

def words : List String := ["תַּנֵּי.", "אֵין", "מַרְגִּילִין", "בְּיוֹם", "טוֹב.", "וְלֹא", "בַחוֹל", "בִּבְכוֹר", "וְלֹא", "בִפְסוּלֵי", "הַמּוּקְדָּשִׁין.", "אָמַר", "רִבִּי", "אָבוּן.", "שֶׁלֹּא", "יְהֵא", "כְעוֹבֶד", "בּוֹ", "עֲבוֹדָה", "בְחַיָיו.", "אָמַר", "רִבִּי", "יוּסְטָא", "בַר", "שׁוּנֶם.", "גָּזְרוּ", "עֲלֵיהֶן", "שֶׁלֹּא", "יִרְעוּ", "אוֹתָן", "עֲדָרִים", "עֲדָרִים.", "אָמַר", "רִבִּי", "מָנָא.", "כָּל", "עַמָּא", "מוֹדֵיי", "מִינְפּוּחַ", "שָׁרֵי.", "לְמִיחְבּוֹט.", "רִבִּי", "חִיָיה", "רַבָּה", "וְרִבִּי", "שִׁמְעוֹן", "בְּרִבִּי.", "חַד", "אָמַר.", "אָסוּר.", "וְחוֹרָנָה", "אָמַר.", "מוּתָּר.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "כָּל", "עַמָּא", "מוֹדֵיי", "לְמִיחְבּוֹט", "אָסוּר.", "לְמִינְפּוּחַ.", "רִבִּי", "חִיָיה", "רַבָּה", "וְרִבִּי", "שִׁמְעוֹן", "בְּרִבִּי.", "חַד", "אָמַר.", "אָסוּר.", "וְחוֹרָנָה", "אָמַר.", "מוּתָּר."]

inductive Status where | allowed | disputed | forbidden deriving DecidableEq
def mana (inflating : Bool) : Status := if inflating then .allowed else .disputed
def yose (inflating : Bool) : Status := if inflating then .disputed else .forbidden

def inPassage (p : Person) : Bool :=
  if p = «rabbi-mana-(ii)» then decide ((words.drop 33).take 2 = ["רִבִּי", "מָנָא."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 54).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-mana-(ii)» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 35).take 6 = ["כָּל", "עַמָּא", "מוֹדֵיי", "מִינְפּוּחַ", "שָׁרֵי.", "לְמִיחְבּוֹט."] ∧
     (words.drop 58).take 6 = ["כָּל", "עַמָּא", "מוֹדֵיי", "לְמִיחְבּוֹט", "אָסוּר.", "לְמִינְפּוּחַ."]) ∧
    ((mana i = .disputed ↔ yose i ≠ .disputed) ∧ mana i ≠ yose i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-mana-(ii)» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 41).take 12 = ["רִבִּי", "חִיָיה", "רַבָּה", "וְרִבִּי", "שִׁמְעוֹן", "בְּרִבִּי.", "חַד", "אָמַר.", "אָסוּר.", "וְחוֹרָנָה", "אָמַר.", "מוּתָּר."]) ∧
    (¬ (mana i = .allowed ∧ yose i = .forbidden)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ManaAndYoseOnTwoProcedures
