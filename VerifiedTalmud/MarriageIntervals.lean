import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MarriageIntervals
open Catalog

/- SOURCE: Jerusalem Yevamot 6:6:1,3. Ammi reports Resh Lakish's
reading of Abraham's ten years in Canaan. The following teaching also
excludes illness of either spouse or his absence overseas. Hanina
bar Agil reports a different cutoff for ketubah in the third marriage.
MODELING: Count disjoint whole years after the relevant starting event.
No partial years, diagnosis or practical advice. Years in the list
are independently marked for each exclusion, possibly overlapping.
The financial comparison considers only marriages one through five
in the passage and holds the stated childlessness condition fixed. -/

structure Year where
  away : Bool
  heIll : Bool
  sheIll : Bool

def excluded (y : Year) := y.away || y.heIll || y.sheIll

def eligible : List Year → Nat
  | [] => 0
  | y :: ys => (if excluded y then 0 else 1) + eligible ys

def skipped : List Year → Nat
  | [] => 0
  | y :: ys => (if excluded y then 1 else 0) + skipped ys

def reached (via source : Person) (ys : List Year) :=
  via = «rabbi-ammi» ∧ source = «rabbi-shimon-b-lakish» ∧ 10 ≤ eligible ys

def attribution1 : List String := ["משנה:", "לֹא", "יִבָּטֵל", "אָדָם", "מִפִּרְיָיה", "וְרִבְיָיה", "אֶלָּא", "אִם", "כֵּן", "יֵשׁ", "לוֹ", "בָנִים.", "בֵּית", "שַׁמַּאי", "אוֹמְרִים", "שְׁנֵי", "זְכָרִים", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "זָכָר", "וּנְקֵיבָה", "שֶׁנֶּאֱמַר", "זָכָר", "וּנְקֵיבָה", "בְּרָאָם.", "נָשָׂא", "אִשָּׁה", "וְשָׁהֲתָה", "עִמּוֹ", "עֶשֶׂר", "שָׁנִים", "וְלֹא", "יָלְדָה", "אֵינוֹ", "רַשַּׁאי", "לִבָּטֵל.", "גֵּירְשָׁהּ", "מוּתֶּרֶת", "לִינָּשֵׂא", "לְאַחֵר", "וְרַשַּׁאי", "הַשֵּׁנִי", "לִשְׁהוֹת", "עִמָּהּ", "עֶשֶׂר", "שָׁנִים", "וְאִם", "הִפִּילָה", "מוֹנָה", "מִשָּׁעָה", "שֶׁהִפִּילָה.", "הָאִישׁ", "מְצוּוֶה", "עַל", "פִּרְיָיה", "וְרִבְיָיה", "אֲבָל", "לא", "הָאִשָּׁה.", "רִבִּי", "יוֹחָנָן", "בֶּן", "בְרוֹקָה", "אוֹמֵר", "עַל", "שְׁנֵיהֶם", "הוּא", "אוֹמֵר", "וַיְבָרֶךְ", "אוֹתָם", "אֱלֹהִים", "וַיֹּאמֶר", "לָהֶם", "אֱלֹהִים", "פְּרוּ", "וּרְבוּ", "וגו׳."]
def attribution2 : List String := ["הלכה:", "לֹא", "יִבָּטֵל", "אָדָם", "מִפִּרְיָיה", "וְרִבְיָיה", "כול׳.", "בֵּית", "שַׁמַּי", "אוֹמְרִים.", "שְׁנֵי", "זְכָרִים.", "שֶׁנֶּאֱמַר", "בְּמֹשֶׁה", "גֵּרְשׁוֹם", "וֶאֱלִיעֶזֶר.", "בֵּית", "הִלֵּל", "אוֹמְרִים.", "זָכָר", "וּנְקֵבָה", "מִבִּרְיָיתוֹ", "שֶׁלְּעוֹלָם.", "שֶׁנֶּאֱמַר", "זָכָר", "וּנְקֵיבָה", "בְּרָאָם.", "אָמַר", "רִבִּי", "בּוּן.", "לָכֵן", "צְרִיכָה", "אֲפִילוּ", "זָכָר", "וּנְקֵבָה.", "דִּלֹ", "כֵן", "הִיא", "מַתְנִיתָא", "מִקּוּלֵּי", "בֵּית", "שַׁמַּי", "וּמֵחוּמְרֵי", "בֵּית", "הִלֵּל.", "בְּנֵי", "בָנִים", "כְּבָנִים.", "בְּנֵי", "בָנוֹת", "אֵינָן", "כְּבָנִים.", "בֶּן", "בֵּן", "וּבַת", "בַּת", "עוֹלִין.", "בַּת", "בֵּן", "וּבֶן", "בַּת", "אֵינָן", "עוֹלִין.", "אַיילוֹנִית", "וְהַסָּרִיס", "וְשֶׁאֵינָן", "רְאוּיִין", "לִוְולָד", "אֵינָן", "עוֹלִין."]
def attribution3 : List String := ["רִבִּי", "אִמִּי", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "טַעֲמָא", "דְהֵן", "תַּנָּיָיא", "מִקֵּץ", "עֶשֶׂר", "שָׁנִים", "לְשֶׁבֵת", "אַבְרָם", "בְּאֶרֶץ", "כְּנָעַן.", "צֵא", "שָׁנִים", "שֶׁעָשָׂה", "בְחוּצָה", "לָאָרֶץ.", "וְתַנֵּי", "כֵן.", "חָלְתָה", "הִיא", "אוֹ", "שֶׁחָלָה", "הוּא", "אוֹ", "שֶׁהָלַךְ", "לוֹ", "לִמְדִינַת", "הַיָּם", "אֵינָן", "עוֹלִין.", "נִישְׂאֵת", "לָרִאשׁוֹן", "וְלֹא", "יָלְדָה", "יֵשׁ", "לָהּ", "כְּתוּבָּה.", "לַשֵּׁינִי", "יֵשׁ", "לָהּ", "כְּתוּבָּה.", "לַשְּׂלִישִׁי", "יֵשׁ", "לָהּ", "כְּתוּבָּה.", "לָרְבִיעִי", "וְלַחֲמִישִׁי", "אֵין", "לָהּ", "כְּתוּבָּה.", "רִבִּי", "חֲנִינָה", "בַּר", "עָגוּל", "בְשֵׁם", "רִבִּי", "חִזְקִיָּה.", "לַשְּׂלִישִׁי", "עַצְמוֹ", "אֵין", "לָהּ", "כְּתוּבָּה.", "נִישֵּׂאת", "לָרְבִיעִי", "וְלַחֲמִישִׁי", "וְלֹא", "יָלְדָה", "מַה", "דְיַחְזְרוּן", "קַדְמַאֵי", "עָלֶיהָ.", "יָכְלָה", "הִיא", "מֵימַר.", "כְּדוֹן", "אִיתְעֲקָרַת", "הַהִיא", "אִיתְּתָא.", "נִישֵּׁאת", "לַחֲמִישִׁי", "וְיָלְדָה", "מַהוּ", "תַחֲזִיר", "עַל", "רְבִיעָיָיא.", "אוֹמֵר", "לָהּ.", "שְׁתִיקוּתֵיךְ", "יָפָה", "מִדִּיבּוּרֵיךְ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-berokah» then decide ((attribution1.drop 60).take 4 = ["רִבִּי", "יוֹחָנָן", "בֶּן", "בְרוֹקָה"]) else
  if p = «moses» then decide ((attribution2.drop 13).take 1 = ["בְּמֹשֶׁה"]) else
  if p = «gershom1» then decide ((attribution2.drop 14).take 1 = ["גֵּרְשׁוֹם"]) else
  if p = «eliezer-son-of-moses» then decide ((attribution2.drop 15).take 1 = ["וֶאֱלִיעֶזֶר."]) else
  if p = «rabbi-abun-jerusalem» then decide ((attribution2.drop 28).take 2 = ["רִבִּי", "בּוּן."]) else
  if p = «abraham» then decide ((attribution3.drop 14).take 1 = ["אַבְרָם"]) else
  if p = «rabbi-hizkiyah» then decide ((attribution3.drop 61).take 2 = ["רִבִּי", "חִזְקִיָּה."]) else
  false

theorem partition (ys : List Year) : eligible ys + skipped ys = ys.length := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    cases h : excluded y <;> simp [eligible,skipped,h] <;> omega

theorem calendar (ys : List Year) :
    (participant «rabbi-yohanan-b-berokah» = true ∧
     participant «moses» = true ∧
     participant «gershom1» = true ∧
     participant «eliezer-son-of-moses» = true ∧
     participant «rabbi-abun-jerusalem» = true ∧
     participant «abraham» = true) ∧
    (reached «rabbi-ammi» «rabbi-shimon-b-lakish» ys ↔ 10 + skipped ys ≤ ys.length) := by
  refine ⟨by decide, ?_⟩
  have := partition ys
  simp only [reached,eq_self,true_and]
  omega

theorem concatenate (xs ys : List Year) : eligible (xs ++ ys) = eligible xs + eligible ys := by
  induction xs with
  | nil => simp [eligible]
  | cons x xs ih => simp [eligible,ih,Nat.add_assoc]

theorem simultaneous (xs ys : List Year) (a b : Bool) :
    (participant «abraham» = true) ∧
    (reached «rabbi-ammi» «rabbi-shimon-b-lakish» (xs ++ ⟨true,a,b⟩ :: ys) ↔
    reached «rabbi-ammi» «rabbi-shimon-b-lakish» (xs ++ ys)) := by
  refine ⟨by decide, ?_⟩
  simp [reached,concatenate,eligible,excluded]

theorem oneYearMatters (xs ys : List Year) (y : Year) :
    (participant «rabbi-yohanan-b-berokah» = true ∧
     participant «moses» = true ∧
     participant «gershom1» = true ∧
     participant «eliezer-son-of-moses» = true ∧
     participant «rabbi-abun-jerusalem» = true ∧
     participant «abraham» = true) ∧
    ((reached «rabbi-ammi» «rabbi-shimon-b-lakish» (xs ++ y :: ys) ∧
      ¬ reached «rabbi-ammi» «rabbi-shimon-b-lakish» (xs ++ ys)) ↔
    excluded y = false ∧ eligible xs + eligible ys = 9) := by
  refine ⟨by decide, ?_⟩
  cases h : excluded y <;> simp [reached,concatenate,eligible,h] <;> omega

theorem restart (before after : List Year) :
    (participant «rabbi-yohanan-b-berokah» = true ∧
     participant «moses» = true ∧
     participant «gershom1» = true ∧
     participant «eliezer-son-of-moses» = true ∧
     participant «rabbi-abun-jerusalem» = true ∧
     participant «abraham» = true) ∧
    ((reached «rabbi-ammi» «rabbi-shimon-b-lakish» (before ++ after) ∧
      ¬ reached «rabbi-ammi» «rabbi-shimon-b-lakish» after) ↔
      eligible after < 10 ∧ 10 - eligible after ≤ eligible before) := by
  refine ⟨by decide, ?_⟩
  simp only [reached,eq_self,true_and,concatenate]
  omega

-- Compare only the reported third-marriage correction. No independent
-- ruling on the other marriages is attributed to Hanina.
def firstScale (i : Nat) := 1 ≤ i ∧ i ≤ 3
def revised (via : Person) (i : Nat) :=
  via = «rebbi-hanina-b-agil» ∧ firstScale i ∧ i ≠ 3

theorem soleChange (i : Nat) (h : 1 ≤ i ∧ i ≤ 5) :
    (participant «rabbi-hizkiyah» = true) ∧
    ((¬ (firstScale i ↔ revised «rebbi-hanina-b-agil» i)) ↔ i = 3) := by
  refine ⟨by decide, ?_⟩
  simp only [revised,firstScale,eq_self,true_and]
  omega

-- Accounting only: hypothetical amounts due in the five cases.
-- This does not assume actual payment or settle later recourse.
def ledger (p : Nat → Prop) (due credited : Nat → Nat) :=
  ∀ i, 1 ≤ i → i ≤ 5 →
    (p i → credited i = due i) ∧ (¬ p i → credited i = 0)

def total (f : Nat → Nat) := f 1 + f 2 + f 3 + f 4 + f 5

theorem aggregateDifference (due a b : Nat → Nat)
    (orig : ledger firstScale due a)
    (amend : ledger (revised «rebbi-hanina-b-agil») due b) :
    (participant «rabbi-hizkiyah» = true) ∧
    (total a = total b + due 3 ∧ (total a = total b ↔ due 3 = 0)) := by
  refine ⟨by decide, ?_⟩
  have entry (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 5) := And.intro (orig i lo hi) (amend i lo hi)
  have e₁ := entry 1 (by decide) (by decide)
  have e₂ := entry 2 (by decide) (by decide)
  have e₃ := entry 3 (by decide) (by decide)
  have e₄ := entry 4 (by decide) (by decide)
  have e₅ := entry 5 (by decide) (by decide)
  simp [revised,firstScale] at e₁ e₂ e₃ e₄ e₅
  unfold total
  omega

end Talmud.MarriageIntervals
