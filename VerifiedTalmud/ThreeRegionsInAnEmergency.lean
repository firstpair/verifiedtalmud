import VerifiedTalmud.Catalog
/-! 3:3:2–3. The flag marks a time of emergency. Rav says the mishna’s three regions were taught for emergency times, when an owner abroad cannot protest. The difference is the years of ‘orlah, the first three years of a tree. Rebbi Ḥanina is left unnamed; the catalog does not settle which Ḥanina of the Jerusalem Talmud this is. -/
namespace Talmud.ThreeRegionsInAnEmergency
open Catalog

def paragraph2 : List String := ["הלכה:", "שָׁלֹשׁ", "אֲרָצוֹת", "לַחֲזָקָה", "כול׳", "רַב", "אָמַר.", "בְּשָׁעַת", "הַחֵירוּם", "שָׁנוּ."]
def paragraph3 : List String := ["אָמַר", "רִבִּי", "חֲנִינָה.", "שְׁנֵי", "עָרְלָה", "בֵּינֵיהוֹן."]

def words : List String := paragraph2 ++ paragraph3
abbrev regionsMatter (emergency : Bool) (regions : Nat) : Bool := emergency && regions == 3
abbrev orlahYear (year : Nat) : Bool := decide (1 ≤ year ∧ year ≤ 3)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 1 = ["רַב"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 1).take 3 = ["שָׁלֹשׁ", "אֲרָצוֹת", "לַחֲזָקָה"]) ∧
    (regionsMatter e 3 = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 13).take 2 = ["שְׁנֵי", "עָרְלָה"]) ∧
    (orlahYear 3 = true ∧ orlahYear 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeRegionsInAnEmergency
