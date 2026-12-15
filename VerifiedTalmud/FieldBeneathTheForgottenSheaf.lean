import VerifiedTalmud.Catalog
/-! 6:6:2. Compare harvested sheaves and standing produce while holding other conditions for forgotten produce fixed. Track the surface beneath the sheaf in the two described settings. -/
namespace Talmud.FieldBeneathTheForgottenSheaf
open Catalog

def words : List String := ["הלכה:", "אָמַר", "רִבִּי", "אִילָּא", "כְּתִיב", "כִּי", "תִקְצוֹר", "קְצִירְךָ", "בְשָׂדֶךְ", "וְשָׁכַחְתָּ", "עוֹמֶר", "בַּשָּׂדֶה.", "עוֹמֶר", "שֶׁסְּבִיבוֹתָיו", "קְצִיר", "וְלֹא", "עוֹמֶר", "שֶׁסְּבִיבוֹתָיו", "קָמָה.", "וְלָמָּה", "עוֹמֶר", "שֶׁסְּבִיבוֹתָיו", "עוֹמָרִין", "וְלֹא", "עוֹמֶר", "שֶׁסְּבִיבוֹתָיו", "קָמָה", "עוֹמֶר", "שֶׁסְּבִיבוֹתָיו", "עוֹמָרִין", "מַה", "שֶׁתַּחְתָּיו", "שָׂדֶה.", "עוֹמֶר", "שֶׁסְּבִיבוֹתָיו", "קָמָה", "מַה", "שֶׁתַּחְתָּיו", "קַשִּׁין."]

inductive Surface where | field | stalks deriving DecidableEq
open Surface
abbrev beneath (standing : Bool) := if standing then stalks else field
abbrev meetsFieldTest (standing : Bool) := beneath standing = field

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 2).take 2 = ["רִבִּי", "אִילָּא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 1).take 4 = ["אָמַר", "רִבִּי", "אִילָּא", "כְּתִיב"] ∧
     (words.drop 12).take 7 = ["עוֹמֶר", "שֶׁסְּבִיבוֹתָיו", "קְצִיר", "וְלֹא", "עוֹמֶר", "שֶׁסְּבִיבוֹתָיו", "קָמָה."]) ∧
    (meetsFieldTest s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 27).take 6 = ["עוֹמֶר", "שֶׁסְּבִיבוֹתָיו", "עוֹמָרִין", "מַה", "שֶׁתַּחְתָּיו", "שָׂדֶה."] ∧
     (words.drop 33).take 6 = ["עוֹמֶר", "שֶׁסְּבִיבוֹתָיו", "קָמָה", "מַה", "שֶׁתַּחְתָּיו", "קַשִּׁין."]) ∧
    (beneath false = field ∧ beneath true = stalks ∧ beneath false ≠ beneath true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FieldBeneathTheForgottenSheaf
