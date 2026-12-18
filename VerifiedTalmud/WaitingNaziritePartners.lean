import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 8:1:5. Rabbi Yaakov the Southerner asks about impurity during the waiting interval for the two partners.
MODEL: Identify the interval prompting his question, not the legal consequence. The shorter term is thirty and the other either thirty or one hundred. Count completed days, assuming simultaneous starts.
-/
namespace Talmud.WaitingNaziritePartners
open Catalog

def test (v : Person) (n t : Nat) := v=«rebbi-jacob-the-southerner» ∧ ((n=30 ∨ n=100) ∧ 30≤t ∧ t<n)

def attribution5 : List String := ["וּמְבִיאִין", "קָרְבַּן", "טוּמְאָה", "וְקָרְבַּן", "טַהֲרָה.", "הָדָא", "בְּעוֹמֵד", "בְּסוֹף", "שְׁלשִׁים.", "אֲבָל", "בְּעוֹמֵד", "בְּתוֹךְ", "שְׁלשִׁים", "מַמֲתִּינִין", "לוֹ", "עַד", "שְׁלשִׁים.", "בְּשֶׁהָיָה", "זֶה", "נְזִיר", "שְׁלשִׁים", "וְזֶה", "נְזִיר", "שְׁלשִׁים.", "אֲבָל", "אִם", "הָיָה", "זֶה", "נְזִיר", "שְׁלשִׁים", "וְזֶה", "נְזִיר", "מֵאָה", "מַמְתִּינִין", "לוֹ", "עַד", "מֵאָה.", "רִבִּי", "יַעֲקֹב", "דְּרוֹמָיָא", "בְּעָא", "קוֹמֵי", "רִבִּי", "יוֹסֵי.", "נִיטְמָא", "בְאוֹתָן", "הַיָּמִים", "מָה", "הֵן.", "אָמַר", "לוֹ.", "כְּמִי", "שֶׁחֲבֵירוֹ", "מְבַקֵּשׁ", "לוֹ", "מֵאֶחָד", "מִן", "הַשּׁוּק."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((attribution5.drop 42).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  false

theorem criterion (n t : Nat) (q : test «rebbi-jacob-the-southerner» n t) :
    (participant «rabbi-yose-b-zevida» = true) ∧
    (n=100 ∧ 0<n-t ∧ n-t≤70) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

theorem boundary (n t d : Nat) (q : test «rebbi-jacob-the-southerner» n t) :
    (participant «rabbi-yose-b-zevida» = true) ∧
    (test «rebbi-jacob-the-southerner» n (t+d) ↔ d<n-t) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

end Talmud.WaitingNaziritePartners
