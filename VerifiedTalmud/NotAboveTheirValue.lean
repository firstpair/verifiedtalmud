import VerifiedTalmud.Catalog
/-! 4:6:1. The first flag marks a sale to Gentiles, the second a sale outside the Land; either frees the slave. A payment above the going price is not allowed for the public good. Rabban Shimon ben Gamliel of the Mishnah is taken as rabban-shimon-b-gamliel-(ii). -/
namespace Talmud.NotAboveTheirValue
open Catalog

def words : List String := ["משנה:", "הַמּוֹכֵר", "אֶת", "עַבְדּוֹ", "לַגּוֹיִם", "אוֹ", "לְחוּצָה", "לָאָרֶץ", "יָצָא", "בֶּן", "חוֹרִין.", "אֵין", "פּוֹדִין", "אֶת", "הַשְּׁבוּיִין", "יוֹתֵר", "עַל", "כְּדֵי", "דְמֵיהֶן", "מִפְּנֵי", "תִיקּוּן", "הָעוֹלָם.", "וְאֵין", "מַבְרִיחִין", "אֶת", "הַשְּׁבוּיִין", "מִפְּנֵי", "תִיקּוּן", "הָעוֹלָם.", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר", "מִפְּנֵי", "תַקָּנַת", "שְׁבוּיִים.", "וְאֵין", "לוֹקְחִין", "סְפָרִים", "תְּפִילִין", "וּמְזוּזוֹת", "מִן", "הַגּוֹיִים", "יוֹתֵר", "עַל", "כְּדֵי", "דְמֵיהֶן", "מִפְּנֵי", "תִיקּוּן", "הָעוֹלָם."]

abbrev freed (soldToGentiles soldAbroad : Bool) : Bool := soldToGentiles || soldAbroad
abbrev ransomAllowed (price paid : Nat) : Prop := paid ≤ price

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 32).take 1 = ["גַּמְלִיאֵל"]) else
  false

theorem textualCase (g a : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 1).take 9 = ["הַמּוֹכֵר", "אֶת", "עַבְדּוֹ", "לַגּוֹיִם", "אוֹ", "לְחוּצָה", "לָאָרֶץ", "יָצָא", "בֶּן"]) ∧
    (freed true a = true ∧ freed g true = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases a <;> decide

theorem consequence (p k : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 11).take 7 = ["אֵין", "פּוֹדִין", "אֶת", "הַשְּׁבוּיִין", "יוֹתֵר", "עַל", "כְּדֵי"]) ∧
    (¬ ransomAllowed p (p + 1 + k) ∧ ransomAllowed p p) := by
  refine ⟨by decide, ?_⟩
  unfold ransomAllowed
  omega

end Talmud.NotAboveTheirValue
