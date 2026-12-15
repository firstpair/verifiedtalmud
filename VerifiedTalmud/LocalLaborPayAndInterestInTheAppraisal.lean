import VerifiedTalmud.Catalog
/-! 5:4:3. Hold the arrangement fixed and compare a restricted reading with Rabban Shimon ben Gamliel’s inclusion of a locality paying extra for exertion. Use coverage only for the described arrangement. No general conclusion about additional payments follows. -/
namespace Talmud.LocalLaborPayAndInterestInTheAppraisal
open Catalog

def words : List String := ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר", "שָׁמִין", "כול׳.", "אֲפִילוּ", "בְמָקוֹם", "שֶׁמַּעֲלִין", "שְׂכַר", "כַּתָּף", "לְמָעוֹת.", "וְאֵינוֹ", "חוֹשֵׁשׁ", "מִשּׁוּם", "רִבִּית."]

abbrev covered (includePaid localPay : Bool) := !localPay || includePaid

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 0).take 4 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 7 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר", "שָׁמִין", "כול׳."] ∧
     (words.drop 7).take 6 = ["אֲפִילוּ", "בְמָקוֹם", "שֶׁמַּעֲלִין", "שְׂכַר", "כַּתָּף", "לְמָעוֹת."]) ∧
    (covered false p ≠ covered true p ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 7).take 6 = ["אֲפִילוּ", "בְמָקוֹם", "שֶׁמַּעֲלִין", "שְׂכַר", "כַּתָּף", "לְמָעוֹת."] ∧
     (words.drop 13).take 4 = ["וְאֵינוֹ", "חוֹשֵׁשׁ", "מִשּׁוּם", "רִבִּית."]) ∧
    (covered true true = true ∧ covered true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LocalLaborPayAndInterestInTheAppraisal
