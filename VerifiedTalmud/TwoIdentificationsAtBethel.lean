import VerifiedTalmud.Catalog
/-! 11:5:4. If the proposals of Rabbi Shmuel bar Rav Yitzḥak and his interlocutor are treated as exclusive alternatives, rejecting the Bethel priest leaves Jonathan ben Gershom as the candidate in the pair. Allowing the possibility that neither proposal succeeds, incompatibility of the two answers alone no longer suffices to infer the second from rejection of the first. -/
namespace Talmud.TwoIdentificationsAtBethel
open Catalog

def words : List String := ["וְהַמְוַותֵּר", "עַל", "דִּבְרֵי", "הַנָּבִיא.", "כְּעִידוֹ", "הַחוֹזֶה.", "אָמַר", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק.", "זֶה", "אֲמַצְיָה", "כֹהֵן", "בֵּיתאֵל.", "אָמַר", "רִבִּי", "יוֹסֵי.", "פִּיתְפּוּתֵי", "בֵצִים", "הָיוּ", "שָׁם.", "וְאֵי", "זֶה", "זֶה.", "זֶה", "יְהוּנָתָן", "בֶּן", "גֵּרְשׁוֹם", "בֶּן", "מְנַשֶּׂה."]

def identifies (first second : Bool) := first ≠ second

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 7).take 5 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק."]) else
  if p = «yehonatan-ben-gershom» then decide ((words.drop 27).take 5 = ["יְהוּנָתָן", "בֶּן", "גֵּרְשׁוֹם", "בֶּן", "מְנַשֶּׂה."]) else
  false

theorem textualCase (a j : Bool) :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «yehonatan-ben-gershom» = true ∧
     (words.drop 12).take 4 = ["זֶה", "אֲמַצְיָה", "כֹהֵן", "בֵּיתאֵל."] ∧
     (words.drop 26).take 6 = ["זֶה", "יְהוּנָתָן", "בֶּן", "גֵּרְשׁוֹם", "בֶּן", "מְנַשֶּׂה."]) ∧
    (identifies a j → (a = false ↔ j = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases j <;> simp [identifies]

theorem consequence  :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «yehonatan-ben-gershom» = true ∧
     (words.drop 19).take 4 = ["פִּיתְפּוּתֵי", "בֵצִים", "הָיוּ", "שָׁם."] ∧
     (words.drop 23).take 9 = ["וְאֵי", "זֶה", "זֶה.", "זֶה", "יְהוּנָתָן", "בֶּן", "גֵּרְשׁוֹם", "בֶּן", "מְנַשֶּׂה."]) ∧
    (¬∀ a j : Bool, ¬(a = true ∧ j = true) → a = false → j = true) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact Bool.false_ne_true (h false false (by decide) rfl)

end Talmud.TwoIdentificationsAtBethel
