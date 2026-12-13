import VerifiedTalmud.Catalog
/-! 9:1:5. Under the compulsion premise identified by Rabbi Yose, the reported case is still one of prior impurity after any common delay in both dates. This says nothing about the opposite order. For an observation after emancipation, the elapsed time since the earlier impurity exceeds the time since release by precisely the prior interval. This is the chronological part of the argument alone. -/
namespace Talmud.NazirAndEmancipationAfterImpurity
open Catalog

def words : List String := ["פְּשִׁיטָא", "דָא", "מִילְּתָא.", "נִיטְמָא", "וְאַחַר", "כָּךְ", "יָצָא", "לְחֵירוּת", "מֵבִיא", "קָרְבַּן", "טוּמְאָה.", "מָהוּ.", "בְּשֶׁכְּפָפוֹ", "רַבּוֹ", "אוֹ", "בְשֶׁלֹּא", "כְפָפוֹ", "רַבּוֹ.", "אִין", "תֵּימַר", "בְּשֶׁכְּפָפוֹ.", "מֵבִיא", "קָרְבַּן", "טוּמְאָה.", "אִין", "תֵּימַר", "בְּשֶׁלֹּא", "כְפָפוֹ.", "רַבּוֹ", "יַשְׁלֵם", "כָּל", "זְמַן", "שֶׁהוּא", "תַחְתָּיו.", "אָמַר", "רִבִּי", "יוֹסֵי.", "בְּשֶׁכְּפָפוֹ", "רַבּוֹ", "אֲנָן", "קַיָימִין.", "שֶׁלֹּא", "תֹאמַר.", "הוֹאִיל", "וְיָצָא", "לְחֵירוּת", "תִּפְקַע", "מִמֶּנּוּ", "נְזִירוּת", "בְּטוּמְאָה.", "לְפוּם", "כֵּן", "צָרַךְ", "מֵימַר.", "מוֹנֶה", "לִנְזִירוּת", "בְטוּמְאָה."]

def beforeFreedom (impurity release : Nat) := impurity < release

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 35).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (i r k : Nat) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 3).take 8 = ["נִיטְמָא", "וְאַחַר", "כָּךְ", "יָצָא", "לְחֵירוּת", "מֵבִיא", "קָרְבַּן", "טוּמְאָה."] ∧
     (words.drop 37).take 4 = ["בְּשֶׁכְּפָפוֹ", "רַבּוֹ", "אֲנָן", "קַיָימִין."]) ∧
    (beforeFreedom (i+k) (r+k) ↔ beforeFreedom i r) := by
  refine ⟨by decide, ?_⟩
  unfold beforeFreedom
  omega

theorem consequence (i r t : Nat) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 43).take 7 = ["הוֹאִיל", "וְיָצָא", "לְחֵירוּת", "תִּפְקַע", "מִמֶּנּוּ", "נְזִירוּת", "בְּטוּמְאָה."] ∧
     (words.drop 54).take 3 = ["מוֹנֶה", "לִנְזִירוּת", "בְטוּמְאָה."]) ∧
    (beforeFreedom i r → r ≤ t → t-i = (t-r)+(r-i) ∧ t-r < t-i) := by
  refine ⟨by decide, ?_⟩
  unfold beforeFreedom
  omega

end Talmud.NazirAndEmancipationAfterImpurity
