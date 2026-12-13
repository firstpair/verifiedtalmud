import VerifiedTalmud.Catalog
/-! 8:3:5. The live-animal limit on joining and the later limit considered for withdrawal leave a distinct interval between slaughter and application of the blood. Assuming the ritual order, any point still open for registration is also before the later limit used in the argument about withdrawal. -/
namespace Talmud.WithdrawalAndThePaschalCount
open Catalog

def words : List String := ["מְנַיִין", "שֶׁהֵן", "נִימְנִין.", "תַּלְמוּד", "לוֹמַר", "בְּמִכְסַת", "נְפָשׁוֹת.", "מְנַיִין", "שֶׁהֵן", "מְמַנִּין.", "נֵאֱמַר", "כָּאן", "שֶׂה", "וְנֶאֱמַר", "בְּמִצְרַיִם", "שֶׂה.", "מַה", "שֶׂה", "שֶׁנֶּאֱמַר", "בְמִצְרַיִם", "חַי", "לֹא", "שָׁחוּט.", "אַף", "שֶׂה", "שֶׁנֶּאֱמַר", "כָּאן", "חַי", "לֹא", "שָׁחוּט.", "מַה", "טַעֲמָא", "דְרִבִּי", "שִׁמְעוֹן.", "אִילּוּ", "מֵתוּ", "בֵין", "שְׁחִיטָה", "לִזְרִיקָה", "שֶׁמָּא", "אֵין", "הַבְּעָלִים", "מִתְכַּפְּרִין.", "מַה", "בֵין", "מֵתוּ", "מַה", "בֵין", "מָשְׁכוּ", "הַבְּעָלִים", "אֶת", "יְדֵיהֶם", "מִמֶּנּוּ."]

def initialAdmission (slaughtered : Bool) := !slaughtered
def releaseWindow (bloodApplied : Bool) := !bloodApplied

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 32).take 2 = ["דְרִבִּי", "שִׁמְעוֹן."]) else
  false

theorem textualCase (s b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 16).take 7 = ["מַה", "שֶׂה", "שֶׁנֶּאֱמַר", "בְמִצְרַיִם", "חַי", "לֹא", "שָׁחוּט."] ∧
     (words.drop 30).take 13 = ["מַה", "טַעֲמָא", "דְרִבִּי", "שִׁמְעוֹן.", "אִילּוּ", "מֵתוּ", "בֵין", "שְׁחִיטָה", "לִזְרִיקָה", "שֶׁמָּא", "אֵין", "הַבְּעָלִים", "מִתְכַּפְּרִין."]) ∧
    ((initialAdmission s = false ∧ releaseWindow b = true) ↔ s = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

theorem consequence (s b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 43).take 10 = ["מַה", "בֵין", "מֵתוּ", "מַה", "בֵין", "מָשְׁכוּ", "הַבְּעָלִים", "אֶת", "יְדֵיהֶם", "מִמֶּנּוּ."]) ∧
    ((b = true → s = true) → initialAdmission s = true → releaseWindow b = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

end Talmud.WithdrawalAndThePaschalCount
