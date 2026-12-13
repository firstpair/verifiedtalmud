import VerifiedTalmud.Catalog
import VerifiedTalmud.OverseasEvidence
/-! 15:10:1–2 and Yevamot 118b:10–11. Decode each affirmative and negative clause in the two printed Hebrew editions. The two death orders are distinct. -/
namespace Talmud.WidowTextParallel
open Catalog

def jt : List String := ["מֵת", "בְּנִי", "וְאַחַר", "כָּךְ", "מֵת", "בַּעֲלִי", "נֶאֱמֶנֶת.", "מֵת", "בַּעֲלִי", "וְאַחַר", "כָּךְ", "מֵת", "בְּנִי", "אֵינָהּ", "נֶאֱמֶנֶת", "וְחוֹשְׁשִׁין", "לִדְבָרֶיהָ", "וְחוֹלֶצֶת", "וְלֹא", "מִתְיַיבֶּמֶת.", "נִיתַּן", "לִי", "בֵן", "בִּמְדִינַת", "הַיָּם", "אָמְרָה", "מֵת", "בְּנִי", "וְאַחַר", "כָּךְ", "בַּעֲלִי", "נֶאֱמֶנֶת", "מֵת", "בַּעֲלִי", "וְאַחַר", "כָּךְ", "בְּנִי", "אֵינָהּ", "נֶאֱמֶנֶת"]
def traveling : List String := ["מת", "בעלי", "ואחר", "כך", "מת", "בני", "נאמנת", "מת", "בני", "ואחר", "כך", "מת", "בעלי", "אינה", "נאמנת"]
def abroad : List String := ["מת", "בני", "ואחר", "כך", "מת", "בעלי", "נאמנת", "מת", "בעלי", "ואחר", "כך", "מת", "בני", "אינה", "נאמנת"]

open OverseasEvidence
inductive Kin where | husband | son deriving DecidableEq
def kin (x : String) : Option Kin :=
  if x = "בני" ∨ x = "בְּנִי" then some .son else
  if x = "בעלי" ∨ x = "בַּעֲלִי" then some .husband else none
def verdict (x : String) : Option Bool :=
  if x = "נאמנת" ∨ x = "נֶאֱמֶנֶת." ∨ x = "נֶאֱמֶנֶת" then some true else
  if x = "אינה" ∨ x = "אֵינָהּ" then some false else none
def clause (s : List String) (i j k : Nat) :=
  (s[i]?.bind kin,s[j]?.bind kin,s[k]?.bind verdict)
def reports (jerusalem born : Bool) :=
  match jerusalem,born with
  | true,false => [clause jt 1 5 6,clause jt 8 12 13]
  | true,true => [clause jt 27 30 31,clause jt 33 36 37]
  | false,false => [clause traveling 1 5 6,clause traveling 8 12 13]
  | false,true => [clause abroad 1 5 6,clause abroad 8 12 13]
theorem transmission (born : Bool) : reports true born = reports false born ↔ born = true := by
  cases born <;> decide
theorem firstChild :
    reports true false = [(some .son,some .husband,some true),(some .husband,some .son,some false)] ∧
    reports false false = [(some .husband,some .son,some true),(some .son,some .husband,some false)] := by decide
def qualified (j : Bool) (h c : Nat) :=
  (some (if h < c then Kin.husband else Kin.son),
   some (if h < c then Kin.son else Kin.husband),some false) ∈ reports j true
theorem both (j : Bool) (h c : Nat) (_ne : h ≠ c) :
    qualified j h c ↔ partialCase «rabbi-ila-jerusalem» «rabbi-akiva» h c ∧ partialCase «rabbi-ila-jerusalem» «rabbi-tarfon» h c := by
  have read : reports j true =
      [(some .son,some .husband,some true),(some .husband,some .son,some false)] := by
    cases j <;> decide
  unfold qualified
  rw [read]
  by_cases d : h < c <;> simp [d,partialCase] <;> decide

end Talmud.WidowTextParallel
