import VerifiedTalmud.Catalog
/-! Megillah 12b:9–11. SOURCE: Rabbi Levi introduces the
interpretation of the seven names. MODEL: compare a word-only lookup to
a local contextual parser. The second תרשיש occurs in the quotation
about a gemstone. The rule refers only to this lemma and its citation. -/
namespace Talmud.SevenAdvisers
open Catalog

def paragraph : List String := ["כרשנא", "אמרו", "מלאכי", "השרת", "לפני", "הקב\"ה", "רבש\"ע", "כלום", "הקריבו", "לפניך", "כרים", "בני", "שנה", "כדרך", "שהקריבו", "ישראל", "לפניך", "שתר", "כלום", "הקריבו", "לפניך", "שתי", "תורין", "אדמתא", "כלום", "בנו", "לפניך", "מזבח", "אדמה", "תרשיש", "כלום", "שימשו", "לפניך", "בבגדי", "כהונה", "דכתיב", "בהו", "(שמות", "כח,", "כ)", "תרשיש", "ושהם", "וישפה", "מרס", "כלום", "מירסו", "בדם", "לפניך", "מרסנא", "כלום", "מירסו", "במנחות", "לפניך", "ממוכן", "כלום", "הכינו", "שלחן", "לפניך"]
def opening : List String := ["ויאמר", "ממוכן", "תנא", "ממוכן", "זה", "המן"]

def decode : String → Option Person
  | "כרשנא" => some «carshena»
  | "שתר" => some «shethar»
  | "אדמתא" => some «admatha»
  | "תרשיש" => some «tarshish»
  | "מרס" => some «meres»
  | "מרסנא" => some «marsena»
  | "ממוכן" => some «memuchan»
  | _ => none

def read (speaker : Person) (xs : List String) : List Person :=
  if speaker=«rabbi-levi» then xs.zip (xs.drop 1) |>.filterMap (fun (x,y) =>
    if y="ושהם" then none else decode x) else []

theorem roster : read «rabbi-levi» paragraph=[«carshena»,«shethar»,«admatha»,«tarshish»,«meres»,«marsena»,«memuchan»] := by decide

theorem uniqueness : (read «rabbi-levi» paragraph).Nodup ∧ (read «rabbi-levi» paragraph).length=7 := by
  rw [roster]
  decide

theorem naive : (paragraph.filterMap decode).count «tarshish»=2 ∧
    (read «rabbi-levi» paragraph).count «tarshish»=1 ∧ (paragraph.filterMap decode).length=8 := by decide

theorem ambiguous (lookup : String → Option Person)
    (adviser : paragraph[29]?.bind lookup = some «tarshish») :
    paragraph[40]?.bind lookup ≠ none := by
  have h : paragraph[40]?=paragraph[29]? := by decide
  rw [h,adviser]
  simp

theorem lastFirst : (read «rabbi-levi» paragraph).getLast?=some «memuchan» ∧
    opening.take 2=["ויאמר","ממוכן"] ∧ opening.drop 3=["ממוכן","זה","המן"] := by decide

def reading {α : Type} (f : Person → α) (words : List String) :=
  words.drop 3=["ממוכן","זה","המן"] ∧ f «memuchan»=f «haman»

theorem localAlias {α : Type} (f : Person → α) (h : reading f opening) :
    (read «rabbi-levi» paragraph).getLast?.map f=some (f «haman») ∧ ¬Function.Injective f := by
  constructor
  · rw [lastFirst.1,Option.map_some,h.2]
  · intro inj
    exact (by decide : «memuchan» ≠ «haman») (inj h.2)

end Talmud.SevenAdvisers
