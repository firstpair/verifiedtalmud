import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 1:5:4. Restrict the alternatives to document and possession. Writing fixes the first as documentary and the argument requires distinct functions. The objection would assign documentary witnesses twice, duplicating work already performed by the first phrase. -/
namespace Talmud.WitnessesToWritingAndPossession
open Catalog

def words : List String := ["חָזְרוֹ", "לִהְיוֹת", "קוֹנִים", "בְּכֶסֶף", "וּבִשְׁטָר", "וּבַחֲזָקָה.", "בְּכֶסֶף.", "שָׂדוֹת", "בַּכֶּסֶף", "יִקְנוּ.", "זֶה", "הַכֶּסֶף.", "וְכָתוֹב", "בַּסֵּפֶר", "וְחָתוֹם", "אֵילּוּ", "עֵידֵי", "שְׁטָר.", "וְהָעֵד", "עֵדִים.", "אֵילּוּ", "עֵידֵי", "חֲזָקָה.", "אוֹ", "אֵינָן", "אֶלָּא", "עֵידֵי", "שְׁטָר.", "כְּבָר", "כָּתוּב", "וְכָתוֹב", "בַּסֵּפֶר", "וְחָתוֹם."]

abbrev meanings385 (firstDoc secondDoc : Bool) := firstDoc && (firstDoc != secondDoc)


def participant (p : Person) : Bool :=
  if p = «jeremiah» then decide ((words.drop 7).take 3 = ["שָׂדוֹת", "בַּכֶּסֶף", "יִקְנוּ."]) else
  false

theorem textualCase (a b : Bool) :
    (participant «jeremiah» = true) ∧
    (((words.drop 12).take 6 = ["וְכָתוֹב", "בַּסֵּפֶר", "וְחָתוֹם", "אֵילּוּ", "עֵידֵי", "שְׁטָר."] ∧
     (words.drop 18).take 5 = ["וְהָעֵד", "עֵדִים.", "אֵילּוּ", "עֵידֵי", "חֲזָקָה."]) ∧
    (meanings385 a b = true ↔ a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a : Bool) :
    (participant «jeremiah» = true) ∧
    (((words.drop 23).take 10 = ["אוֹ", "אֵינָן", "אֶלָּא", "עֵידֵי", "שְׁטָר.", "כְּבָר", "כָּתוּב", "וְכָתוֹב", "בַּסֵּפֶר", "וְחָתוֹם."]) ∧
    (meanings385 a a = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.WitnessesToWritingAndPossession
